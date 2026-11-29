#include <cuda_runtime.h>
__constant__ int CX[27] = {0,1,-1,0,0,0,0,1,-1,1,-1,1,-1,1,-1,0,0,0,0,1,-1,1,-1,1,-1,1,-1};
__constant__ int CY[27] = {0,0,0,1,-1,0,0,1,1,-1,-1,0,0,0,0,1,-1,1,-1,1,1,-1,-1,1,1,-1,-1};
__constant__ int CZ[27] = {0,0,0,0,0,1,-1,0,0,0,0,1,1,-1,-1,1,1,-1,-1,1,1,1,1,-1,-1,-1,-1};
__constant__ float W[27] = {64.f/216,16.f/216,16.f/216,16.f/216,16.f/216,16.f/216,16.f/216,4.f/216,4.f/216,4.f/216,4.f/216,4.f/216,4.f/216,4.f/216,4.f/216,4.f/216,4.f/216,4.f/216,4.f/216,1.f/216,1.f/216,1.f/216,1.f/216,1.f/216,1.f/216,1.f/216,1.f/216};

__global__ void step_f32(int nx, int ny, int nz, const float* __restrict__ fin, float* __restrict__ fout) {
    int idx = blockIdx.x * blockDim.x + threadIdx.x, nc = nx * ny * nz;
    if (idx >= nc) return;
    int x = idx % nx, y = (idx / nx) % ny, z = idx / (nx * ny);
    float rho = 0.f, mx = 0.f, my = 0.f, mz = 0.f;
    for (int q = 0; q < 27; ++q) { float f = fin[q * nc + idx]; rho += f; mx += f * CX[q]; my += f * CY[q]; mz += f * CZ[q]; }
    for (int q = 0; q < 27; ++q) {
        float feq = W[q] * (rho + 3.f * (CX[q]*mx + CY[q]*my + CZ[q]*mz));
        float fn = (1.f / 7.f) * fin[q * nc + idx] + (6.f / 7.f) * feq;
        int dst = (((z + CZ[q] + nz) % nz) * ny + ((y + CY[q] + ny) % ny)) * nx + ((x + CX[q] + nx) % nx);
        fout[q * nc + dst] = fn;
    }
}
extern "C" double run_f32_100k(int n) {
    size_t nc = (size_t)n * n * n, bytes = nc * 27 * sizeof(float);
    float *hf = new float[nc * 27], *da, *db;
    float w[27] = {64,16,16,16,16,16,16,4,4,4,4,4,4,4,4,4,4,4,4,1,1,1,1,1,1,1,1};
    double m0 = 0.0;
    for (size_t i = 0; i < nc; ++i) for (int q = 0; q < 27; ++q) {
        float v = (w[q] / 216.f) * (1.0f + 0.01f * (i % 17));
        hf[q * nc + i] = v; m0 += (double)v;
    }
    cudaMalloc(&da, bytes); cudaMalloc(&db, bytes); cudaMemcpy(da, hf, bytes, cudaMemcpyHostToDevice);
    for (int s = 0; s < 100000; ++s) { step_f32<<<(nc+255)/256, 256>>>(n, n, n, da, db); float* t = da; da = db; db = t; }
    cudaMemcpy(hf, da, bytes, cudaMemcpyDeviceToHost);
    double m1 = 0.0; for (size_t i = 0; i < nc * 27; ++i) m1 += (double)hf[i];
    delete[] hf; cudaFree(da); cudaFree(db);
    return (m1 - m0) / m0 * 100.0;
}
