import ctypes, os, time
import numpy as np
from scipy.integrate import solve_ivp

QN, QD, SC = 75, 1012, 10**12
lib = ctypes.CDLL(os.path.abspath("code/liblorenz_128.so"))
p64 = np.ctypeslib.ndpointer(dtype=np.int64, flags="C_CONTIGUOUS")
lib.run_uq.argtypes = (ctypes.c_int64,)*3 + (ctypes.c_int,)*3 + (p64,)*3

def lf(t, s):
    x, y, z = s
    return (10.0*(y-x), x*(28.0-z)-y, x*y-(8.0/3.0)*z)

def cpp(y0i, n, sub, sgn=1):
    ox, oy, oz = np.zeros(n, np.int64), np.zeros(n, np.int64), np.zeros(n, np.int64)
    t0 = time.perf_counter()
    lib.run_uq(*y0i, n, sub, sgn, ox, oy, oz)
    return ox, oy, oz, time.perf_counter() - t0
y0 = (1.0, 1.0, 1.0)
y0i = tuple(int(v * SC) for v in y0)
base = 200
tend = base * (QN / QD)
teval = np.linspace(0, tend, base + 1)
ref = solve_ivp(lf, (0, tend), y0, method="DOP853", t_eval=teval, rtol=1e-13, atol=1e-13)

for m, tol in (("RK45", 1e-4), ("RK45", 1e-6), ("RK45", 1e-9), ("LSODA", 1e-7)):
    t0 = time.perf_counter()
    sol = solve_ivp(lf, (0, tend), y0, method=m, t_eval=teval, rtol=tol, atol=tol)
    print(f"SciPy {m:<5} ({tol:.0e}) | {(time.perf_counter()-t0)*1000:6.2f} ms | RMSE: {np.sqrt(np.mean((ref.y-sol.y)**2)):.3e}")

for sub in (1, 2, 4, 8, 16):
    ox, oy, oz, dt = cpp(y0i, base*sub, sub, 1)
    tr = np.vstack((np.append(1.0, ox[sub-1::sub]/SC), np.append(1.0, oy[sub-1::sub]/SC), np.append(1.0, oz[sub-1::sub]/SC)))
    print(f"UQ C++128 (q/{sub:<2}) | {dt*1000:6.2f} ms | RMSE: {np.sqrt(np.mean((ref.y-tr)**2)):.3e}")

oxf, oyf, ozf, _ = cpp(y0i, 1600, 8, 1)
oxb, oyb, ozb, _ = cpp((int(oxf[-1]), int(oyf[-1]), int(ozf[-1])), 1600, 8, -1)
print(f"Reversibilitaet UQ : {np.linalg.norm((oxb[-1]/SC-1, oyb[-1]/SC-1, ozb[-1]/SC-1)):.3e}")

oxl, oyl, ozl, dtl = cpp(y0i, 100000, 8, 1)
zl = ozl / SC
print(f"100k Schritte Zeit : {dtl*1000:.2f} ms | r_max={np.max(np.sqrt((oxl/SC)**2+(oyl/SC)**2+zl**2)):.2f} | <z>={np.mean(zl):.2f}")
