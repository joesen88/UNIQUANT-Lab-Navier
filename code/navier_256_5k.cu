#include <cstdint>
#include <cuda_runtime.h>
using int128 = __int128_t;

__constant__ int CX[27] = {0, 1,-1, 0, 0, 0, 0, 1,-1, 1,-1, 1,-1, 1,-1, 0, 0, 0, 0, 1,-1, 1,-1, 1,-1, 1,-1};
__constant__ int CY[27] = {0, 0, 0, 1,-1, 0, 0, 1, 1,-1,-1, 0, 0, 0, 0, 1,-1, 1,-1, 1, 1,-1,-1, 1, 1,-1,-1};
__constant__ int CZ[27] = {0, 0, 0, 0, 0, 1,-1, 0, 0, 0, 0, 1, 1,-1,-1, 1, 1,-1,-1, 1, 1, 1, 1,-1,-1,-1,-1};
__constant__ int WT[27] = {64, 16,16,16,16,16,16, 4,4,4,4,4,4,4,4,4,4,4,4, 1,1,1,1,1,1,1,1};
__global__ void init_grid(size_t n_cells, int64_t* f) {
    size_t idx = (size_t)blockIdx.x * blockDim.x + threadIdx.x;
    if (idx >= n_cells) return;
    int64_t base = 1000000000LL;
    for (int q = 0; q < 27; ++q) f[(size_t)q * n_cells + idx] = WT[q] * base;
    if (idx < n_cells / 2) { f[1 * n_cells + idx] += 100000000LL; f[2 * n_cells + idx] -= 100000000LL; }
}

__global__ void step_256(int nx, int ny, int nz, const int64_t* __restrict__ fin, int64_t* __restrict__ fout) {
    size_t idx = (size_t)blockIdx.x * blockDim.x + threadIdx.x;
    size_t nc = (size_t)nx * ny * nz;
    if (idx >= nc) return;
    int x = idx % nx, y = (idx / nx) % ny, z = idx / (nx * ny);
    int128 rho = 0, mx = 0, my = 0, mz = 0;
    for (int q = 0; q < 27; ++q) {
        int128 fq = fin[(size_t)q * nc + idx];
        rho += fq; mx += fq * CX[q]; my += fq * CY[q]; mz += fq * CZ[q];
    }
    int128 sum_m = 0;
    for (int q = 1; q < 27; ++q) {
        int128 fq = fin[(size_t)q * nc + idx];
        int128 fn = (216 * fq + (int128)WT[q] * (7 * rho + 21 * (CX[q]*mx + CY[q]*my + CZ[q]*mz))) / 1512;
        sum_m += fn;
        size_t dst = ((size_t)((z + CZ[q] + nz) % nz) * ny + ((y + CY[q] + ny) % ny)) * nx + ((x + CX[q] + nx) % nx);
        fout[(size_t)q * nc + dst] = (int64_t)fn;
    }
    fout[idx] = (int64_t)(rho - sum_m);
}
__global__ void sum_cell_mass(size_t nc, const int64_t* f, unsigned long long* total) {
    size_t idx = (size_t)blockIdx.x * blockDim.x + threadIdx.x;
    if (idx >= nc) return;
    unsigned long long s = 0;
    for (int q = 0; q < 27; ++q) s += (unsigned long long)f[(size_t)q * nc + idx];
    atomicAdd(total, s);
}

struct GpuCtx { int64_t *da, *db; size_t nc; };
extern "C" void* init_256(int nx, int ny, int nz) {
    GpuCtx* ctx = new GpuCtx{nullptr, nullptr, (size_t)nx * ny * nz};
    size_t bytes = ctx->nc * 27 * sizeof(int64_t);
    if (cudaMalloc(&ctx->da, bytes) != cudaSuccess || cudaMalloc(&ctx->db, bytes) != cudaSuccess) return nullptr;
    init_grid<<<(ctx->nc + 255) / 256, 256>>>(ctx->nc, ctx->da); cudaDeviceSynchronize();
    return ctx;
}
extern "C" float run_chunk_256(void* p, int nx, int ny, int nz, int steps) {
    GpuCtx* c = (GpuCtx*)p;
    cudaEvent_t a, b; cudaEventCreate(&a); cudaEventCreate(&b); cudaEventRecord(a);
    for (int s = 0; s < steps; ++s) {
        step_256<<<(c->nc + 255) / 256, 256>>>(nx, ny, nz, c->da, c->db);
        int64_t* t = c->da; c->da = c->db; c->db = t;
    }
    cudaEventRecord(b); cudaEventSynchronize(b);
    float ms = 0; cudaEventElapsedTime(&ms, a, b); return ms;
}
extern "C" uint64_t get_mass_256(void* p, int free_mem) {
    GpuCtx* c = (GpuCtx*)p; unsigned long long *dm, hm = 0;
    cudaMalloc(&dm, 8); cudaMemset(dm, 0, 8);
    sum_cell_mass<<<(c->nc + 255) / 256, 256>>>(c->nc, c->da, dm);
    cudaMemcpy(&hm, dm, 8, cudaMemcpyDeviceToHost); cudaFree(dm);
    if (free_mem) { cudaFree(c->da); cudaFree(c->db); delete c; }
    return (uint64_t)hm;
}
