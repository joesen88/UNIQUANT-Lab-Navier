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
__global__ void init_8g(int64_t n, S* st) {
    int64_t p = (int64_t)blockIdx.x * blockDim.x + threadIdx.x;
    if (p < n) st[p] = {SC + (int128)p * 10LL, SC, SC};
}
__global__ void step_8g(int64_t n, int steps, int sub, S* st) {
    int64_t p = (int64_t)blockIdx.x * blockDim.x + threadIdx.x;
    if (p >= n) return;
    S c = st[p];
    for (int i = 0; i < steps; ++i) c = rk4(c, sub);
    st[p] = c;
}
extern "C" void* alloc_8g(int64_t n) {
    S* d; if (cudaMalloc(&d, n * sizeof(S)) != cudaSuccess) return nullptr;
    init_8g<<<(n + 255) / 256, 256>>>(n, d); cudaDeviceSynchronize(); return d;
}
extern "C" float step_8g_run(void* d, int64_t n, int steps, int sub) {
    cudaEvent_t a, b; cudaEventCreate(&a); cudaEventCreate(&b); cudaEventRecord(a);
    step_8g<<<(n + 255) / 256, 256>>>(n, steps, sub, (S*)d);
    cudaEventRecord(b); cudaEventSynchronize(b);
    float ms = 0; cudaEventElapsedTime(&ms, a, b); return ms;
}
extern "C" void free_8g(void* d, int64_t* sample_z) {
    S h; cudaMemcpy(&h, d, sizeof(S), cudaMemcpyDeviceToHost);
    *sample_z = (int64_t)h.z; cudaFree(d);
}
