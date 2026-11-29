#include <cstdint>
#include <cmath>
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
extern "C" void run_mega(int64_t x, int64_t y, int64_t z, int64_t n, int sub, double* stats) {
    S c = {(int128)x, (int128)y, (int128)z};
    double sum_z = 0.0, sum_z2 = 0.0, max_r2 = 0.0;
    for (int64_t i = 0; i < n; ++i) {
        c = rk4(c, sub);
        double dx = (double)c.x / SC, dy = (double)c.y / SC, dz = (double)c.z / SC;
        sum_z += dz; sum_z2 += dz * dz;
        double r2 = dx*dx + dy*dy + dz*dz;
        if (r2 > max_r2) max_r2 = r2;
    }
    stats[0] = sum_z / n;
    stats[1] = std::sqrt(sum_z2 / n - stats[0]*stats[0]);
    stats[2] = std::sqrt(max_r2);
    stats[3] = (double)c.x / SC;
}
