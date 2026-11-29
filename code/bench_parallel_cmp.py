import ctypes, os, time
import numpy as np
from multiprocessing import Pool
from scipy.integrate import solve_ivp

lib = ctypes.CDLL(os.path.abspath("code/liblorenz_omp.so"))
p_dbl = np.ctypeslib.ndpointer(dtype=np.float64, flags="C_CONTIGUOUS")
lib.run_ensemble.argtypes = (ctypes.c_int, ctypes.c_int, ctypes.c_int, p_dbl)
lib.run_ensemble.restype = ctypes.c_int

n_traj, steps = 10_000, 10_000
z_16 = np.zeros(n_traj, dtype=np.float64)
t0 = time.perf_counter()
lib.run_ensemble(n_traj, steps, 8, z_16)
dt_uq = time.perf_counter() - t0
print(f"UNIQUANT C++128 (16 Threads) : {dt_uq:.4f} s (100M Schritte)")
t_end = steps * (75 / (1012 * 8))

def solve_one(p):
    x0 = 1.0 + p * 1e-9
    sol = solve_ivp(
        lambda t, s: (10.0*(s[1]-s[0]), s[0]*(28.0-s[2])-s[1], s[0]*s[1]-(8.0/3.0)*s[2]),
        (0, t_end), (x0, 1.0, 1.0), method="RK45", rtol=1e-6, atol=1e-6
    )
    return sol.y[2, -1]

t0 = time.perf_counter()
with Pool(16) as pool:
    z_sp = np.array(pool.map(solve_one, range(n_traj), chunksize=250))
dt_sp = time.perf_counter() - t0

print(f"SciPy RK45      (16 Kerne)   : {dt_sp:.4f} s (Speedup UQ: {dt_sp/dt_uq:.1f}x)")
print(f"Ensemble <z> (UQ vs SciPy)   : {np.mean(z_16):.4f} vs {np.mean(z_sp):.4f}")
