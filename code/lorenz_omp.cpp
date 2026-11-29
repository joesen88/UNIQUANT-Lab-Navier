#include <cstdint>
#include <omp.h>
using int128 = __int128_t;
constexpr int128 QN = 75, QD = 1012, SC = 1000000000000LL;
struct S { int128 x, y, z; };
inline S rhs(const S& s) {
    return {10*(s.y-s.x), (s.x*(28*SC-s.z))/SC - s.y, (s.x*s.y)/SC - (8*s.z)/3};
}
inline S rk4(const S& s, int128 sub) {
    int128 dn = QN, dd = QD * sub;
    S k1 = rhs(s);
    S k2 = rhs({s.x+(k1.x*dn)/(2*dd), s.y+(k1.y*dn)/(2*dd), s.z+(k1.z*dn)/(2*dd)});
    S k3 = rhs({s.x+(k2.x*dn)/(2*dd), s.y+(k2.y*dn)/(2*dd), s.z+(k2.z*dn)/(2*dd)});
    S k4 = rhs({s.x+(k3.x*dn)/dd, s.y+(k3.y*dn)/dd, s.z+(k3.z*dn)/dd});
    return {s.x+((k1.x+2*k2.x+2*k3.x+k4.x)*dn)/(6*dd),
            s.y+((k1.y+2*k2.y+2*k3.y+k4.y)*dn)/(6*dd),
            s.z+((k1.z+2*k2.z+2*k3.z+k4.z)*dn)/(6*dd)};
}
extern "C" int run_ensemble(int n_traj, int steps, int sub, double* out_z) {
    int threads = 0;
    #pragma omp parallel
    {
        #pragma omp single
        threads = omp_get_num_threads();
        #pragma omp for schedule(static)
        for (int p = 0; p < n_traj; ++p) {
            S c = {SC + (int128)p * 1000LL, SC, SC};
            for (int i = 0; i < steps; ++i) c = rk4(c, sub);
            out_z[p] = (double)c.z / SC;
        }
    }
    return threads;
}
