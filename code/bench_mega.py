import ctypes, os, time
import numpy as np
from scipy.integrate import solve_ivp

SC, QN, QD = 10**12, 75, 1012
lib = ctypes.CDLL(os.path.abspath("code/liblorenz_mega.so"))
p_dbl = np.ctypeslib.ndpointer(dtype=np.float64, flags="C_CONTIGUOUS")
lib.run_mega.argtypes = (ctypes.c_int64,)*4 + (ctypes.c_int, p_dbl)

def lf(t, s):
    x, y, z = s
    return (10.0*(y-x), x*(28.0-z)-y, x*y-(8.0/3.0)*z)

for steps in (1_000_000, 10_000_000, 100_000_000):
    st = np.zeros(4, dtype=np.float64)
    t0 = time.perf_counter()
    lib.run_mega(SC, SC, SC, steps, 8, st)
    dt = time.perf_counter() - t0
    msteps = (steps / 1e6) / dt
    print(f"UQ {steps:>11,d} Schritte | {dt:7.3f} s ({msteps:6.1f} MSteps/s) | <z>={st[0]:.4f} | std={st[1]:.4f} | r_max={st[2]:.2f}")

t_10m = 10_000_000 * (QN / (QD * 8))
t0 = time.perf_counter()
sol = solve_ivp(lf, (0, t_10m), (1.0, 1.0, 1.0), method="RK45", rtol=1e-6, atol=1e-6)
dt_sp = time.perf_counter() - t0
print(f"SciPy RK45 (t={t_10m:.0f}s) | {dt_sp:7.3f} s ({len(sol.t):,d} Schritte) | <z>={np.mean(sol.y[2]):.4f}")
