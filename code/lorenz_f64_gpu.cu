#include <cstdint>
#include <cuda_runtime.h>

struct S64 { double x, y, z; };

__device__ inline S64 rhs64(const S64& s) {
    return {10.0 * (s.y - s.x), s.x * (28.0 - s.z) - s.y, s.x * s.y - (8.0 / 3.0) * s.z};
}
__device__ inline S64 rk4_64(const S64& s, double dt) {
    S64 k1 = rhs64(s);
    S64 k2 = rhs64({s.x + 0.5*dt*k1.x, s.y + 0.5*dt*k1.y, s.z + 0.5*dt*k1.z});
    S64 k3 = rhs64({s.x + 0.5*dt*k2.x, s.y + 0.5*dt*k2.y, s.z + 0.5*dt*k2.z});
    S64 k4 = rhs64({s.x + dt*k3.x,     s.y + dt*k3.y,     s.z + dt*k3.z});
    return {s.x + (dt/6.0)*(k1.x + 2.0*k2.x + 2.0*k3.x + k4.x),
            s.y + (dt/6.0)*(k1.y + 2.0*k2.y + 2.0*k3.y + k4.y),
            s.z + (dt/6.0)*(k1.z + 2.0*k2.z + 2.0*k3.z + k4.z)};
}
__global__ void kernel_f64(int n_traj, int steps, double dt, double* out_z) {
    int p = blockIdx.x * blockDim.x + threadIdx.x;
    if (p >= n_traj) return;
    S64 c = {1.0 + (double)p * 1e-9, 1.0, 1.0};
    for (int i = 0; i < steps; ++i) c = rk4_64(c, dt);
    out_z[p] = c.z;
}

extern "C" float run_cuda_f64(int n_traj, int steps, double dt, double* h_z) {
    double* d_z;
    size_t bytes = (size_t)n_traj * sizeof(double);
    cudaMalloc(&d_z, bytes);
    cudaEvent_t st, sp; cudaEventCreate(&st); cudaEventCreate(&sp);
    cudaEventRecord(st);
    kernel_f64<<<(n_traj + 255) / 256, 256>>>(n_traj, steps, dt, d_z);
    cudaEventRecord(sp); cudaEventSynchronize(sp);
    float ms = 0; cudaEventElapsedTime(&ms, st, sp);
    cudaMemcpy(h_z, d_z, bytes, cudaMemcpyDeviceToHost);
    cudaFree(d_z);
    return ms;
}
