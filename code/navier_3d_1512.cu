#include <cstdint>
#include <cuda_runtime.h>

using int128 = __int128_t;

// D3Q27 Richtungsvektoren (cx, cy, cz) und exakte Gewichte W_i (Summe = 216)
__constant__ int CX[27] = {0, 1,-1, 0, 0, 0, 0, 1,-1, 1,-1, 1,-1, 1,-1, 0, 0, 0, 0, 1,-1, 1,-1, 1,-1, 1,-1};
__constant__ int CY[27] = {0, 0, 0, 1,-1, 0, 0, 1, 1,-1,-1, 0, 0, 0, 0, 1,-1, 1,-1, 1, 1,-1,-1, 1, 1,-1,-1};
__constant__ int CZ[27] = {0, 0, 0, 0, 0, 1,-1, 0, 0, 0, 0, 1, 1,-1,-1, 1, 1,-1,-1, 1, 1, 1, 1,-1,-1,-1,-1};
__constant__ int WT[27] = {64, 16,16,16,16,16,16, 4,4,4,4,4,4,4,4,4,4,4,4, 1,1,1,1,1,1,1,1};
__global__ void d3q27_step(int nx, int ny, int nz, const int64_t* __restrict__ f_in, int64_t* __restrict__ f_out) {
    int idx = blockIdx.x * blockDim.x + threadIdx.x;
    int n_cells = nx * ny * nz;
    if (idx >= n_cells) return;

    int x = idx % nx, y = (idx / nx) % ny, z = idx / (nx * ny);
    int128 rho = 0, mx = 0, my = 0, mz = 0;

    for (int q = 0; q < 27; ++q) {
        int128 fq = f_in[(size_t)q * n_cells + idx];
        rho += fq; mx += fq * CX[q]; my += fq * CY[q]; mz += fq * CZ[q];
    }

    for (int q = 0; q < 27; ++q) {
        int128 fq = f_in[(size_t)q * n_cells + idx];
        // Exaktes 1512-Gleichgewicht: 7 * W_q * (rho + 3 * c_q . m) / 1512
        int128 feq_1512 = (int128)WT[q] * (7 * rho + 21 * (CX[q]*mx + CY[q]*my + CZ[q]*mz));
        // Relaxation 1296/1512 = 6/7 (Step 157 & 171)
        int128 f_new = (216 * fq + feq_1512) / 1512;

        int xn = (x + CX[q] + nx) % nx;
        int yn = (y + CY[q] + ny) % ny;
        int zn = (z + CZ[q] + nz) % nz;
        int dst = (zn * ny + yn) * nx + xn;
        f_out[(size_t)q * n_cells + dst] = (int64_t)f_new;
    }
}
extern "C" float run_d3q27_gpu(int nx, int ny, int nz, int steps, int64_t* h_f) {
    size_t n_cells = (size_t)nx * ny * nz;
    size_t bytes = n_cells * 27 * sizeof(int64_t);
    int64_t *d_a, *d_b;
    cudaMalloc(&d_a, bytes); cudaMalloc(&d_b, bytes);
    cudaMemcpy(d_a, h_f, bytes, cudaMemcpyHostToDevice);

    cudaEvent_t st, sp; cudaEventCreate(&st); cudaEventCreate(&sp);
    cudaEventRecord(st);
    int blocks = (n_cells + 255) / 256;
    for (int s = 0; s < steps; ++s) {
        d3q27_step<<<blocks, 256>>>(nx, ny, nz, d_a, d_b);
        int64_t* tmp = d_a; d_a = d_b; d_b = tmp;
    }
    cudaEventRecord(sp); cudaEventSynchronize(sp);
    float ms = 0; cudaEventElapsedTime(&ms, st, sp);

    cudaMemcpy(h_f, d_a, bytes, cudaMemcpyDeviceToHost);
    cudaFree(d_a); cudaFree(d_b);
    return ms;
}
