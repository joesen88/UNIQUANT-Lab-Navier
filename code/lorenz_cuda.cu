#include <cstdint>
#include <cuda_runtime.h>
using int128 = __int128_t;
constexpr int128 QN = 75, QD = 1012, SC = 1000000000000LL;
struct S { int128 x, y, z; };

__device__ inline S rhs(const S& s) {
    return {10*(s.y-s.x), (s.x*(28*SC-s.z))/SC - s.y, (s.x*s.y)/SC - (8*s.z)/3};
}
__device__ inline S rk4(const S& s, int128 sub) {
    int128 dn = QN, dd = QD * sub;
    S k1 = rhs(s);
    S k2 = rhs({s.x+(k1.x*dn)/(2*dd), s.y+(k1.y*dn)/(2*dd), s.z+(k1.z*dn)/(2*dd)});
    S k3 = rhs({s.x+(k2.x*dn)/(2*dd), s.y+(k2.y*dn)/(2*dd), s.z+(k2.z*dn)/(2*dd)});
    S k4 = rhs({s.x+(k3.x*dn)/dd, s.y+(k3.y*dn)/dd, s.z+(k3.z*dn)/dd});
    return {s.x+((k1.x+2*k2.x+2*k3.x+k4.x)*dn)/(6*dd),
            s.y+((k1.y+2*k2.y+2*k3.y+k4.y)*dn)/(6*dd),
            s.z+((k1.z+2*k2.z+2*k3.z+k4.z)*dn)/(6*dd)};
}
__global__ void lorenz_kernel(int n_traj, int steps, int sub, int64_t* out_z) {
    int p = blockIdx.x * blockDim.x + threadIdx.x;
    if (p >= n_traj) return;
    S c = {SC + (int128)p * 1000LL, SC, SC};
    for (int i = 0; i < steps; ++i) c = rk4(c, sub);
    out_z[p] = (int64_t)c.z;
}

extern "C" float run_cuda_lorenz(int n_traj, int steps, int sub, int64_t* h_z) {
    int64_t* d_z;
    size_t bytes = n_traj * sizeof(int64_t);
    cudaMalloc(&d_z, bytes);
    cudaEvent_t st, sp; cudaEventCreate(&st); cudaEventCreate(&sp);
    cudaEventRecord(st);
    lorenz_kernel<<<(n_traj + 255) / 256, 256>>>(n_traj, steps, sub, d_z);
    cudaEventRecord(sp); cudaEventSynchronize(sp);
    float ms = 0; cudaEventElapsedTime(&ms, st, sp);
    cudaMemcpy(h_z, d_z, bytes, cudaMemcpyDeviceToHost);
    cudaFree(d_z);
    return ms;
}
