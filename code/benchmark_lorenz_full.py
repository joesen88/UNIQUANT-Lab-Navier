import ctypes, os, time
import numpy as np
from scipy.integrate import solve_ivp

Q_NUM, Q_DEN, SCALE = 75, 1012, 10**12
lib = ctypes.CDLL(os.path.abspath("code/liblorenz_128.so"))
p64 = np.ctypeslib.ndpointer(dtype=np.int64, flags="C_CONTIGUOUS")
lib.run_uq.argtypes = [ctypes.c_int64]*3 + [ctypes.c_int]*3 + [p64]*3

def lorenz_f(t, s):
    return [10.0*(s[1]-s[0]), s[0]*(28.0-s[2])-s[1], s[0]*s[1]-(8.0/3.0)*s[2]]

def run_cpp(y0i, n, sub, sgn=1):
    ox, oy, oz = np.zeros(n, np.int64), np.zeros(n, np.int64), np.zeros(n, np.int64)
    t0 = time.perf_counter()
    lib.run_uq(y0i[0], y0i[1], y0i[2], n, sub, sgn, ox, oy, oz)
    return ox, oy, oz, time.perf_counter() - t0

def py_step(x, y, z, sub):
    dn, dd = Q_NUM, Q_DEN * sub
    rhs = lambda a, b, c: (10*(b-a), (a*(28*SCALE-c))//SCALE - b, (a*b)//SCALE - (8*c)//3)
    k1 = rhs(x, y, z)
    k2 = rhs(x+(k1[0]*dn)//(2*dd), y+(k1[1]*dn)//(2*dd), z+(k1[2]*dn)//(2*dd))
    k3 = rhs(x+(k2[0]*dn)//(2*dd), y+(k2[1]*dn)//(2*dd), z+(k2[2]*dn)//(2*dd))
    k4 = rhs(x+(k3[0]*dn)//dd, y+(k3[1]*dn)//dd, z+(k3[2]*dn)//dd)
    return (x+((k1[0]+2*k2[0]+2*k3[0]+k4[0])*dn)//(6*dd),
            y+((k1[1]+2*k2[1]+2*k3[1]+k4[1])*dn)//(6*dd),
            z+((k1[2]+2*k2[2]+2*k3[2]+k4[2])*dn)//(6*dd))
y0 = [1.0, 1.0, 1.0]
y0i = [int(v * SCALE) for v in y0]
base = 200
t_end = base * (Q_NUM / Q_DEN)
t_eval = np.linspace(0, t_end, base + 1)
ref = solve_ivp(lorenz_f, (0, t_end), y0, method="DOP853", t_eval=t_eval, rtol=1e-13, atol=1e-13)

print("=== 1. WORK-PRECISION (t ≈ 14.82s) ===")
for m, tol in [("RK45", 1e-4), ("RK45", 1e-6), ("RK45", 1e-9), ("LSODA", 1e-7), ("DOP853", 1e-9)]:
    t0 = time.perf_counter()
    sol = solve_ivp(lorenz_f, (0, t_end), y0, method=m, t_eval=t_eval, rtol=tol, atol=tol)
    dt = (time.perf_counter() - t0) * 1000
    print(f"SciPy {m:<6} ({tol:.0e}) | {dt:7.3f} ms | RMSE: {np.sqrt(np.mean((ref.y - sol.y)**2)):.3e}")

for sub in:
    ox, oy, oz, dt = run_cpp(y0i, base * sub, sub, 1)
    tr = np.vstack([np.concatenate([[y0[0]], ox[sub-1::sub]/SCALE]),
                    np.concatenate([[y0[1]], oy[sub-1::sub]/SCALE]),
                    np.concatenate([[y0[2]], oz[sub-1::sub]/SCALE])])
    print(f"UQ C++128 (q/{sub:<2})   | {dt*1000:7.3f} ms | RMSE: {np.sqrt(np.mean((ref.y - tr)**2)):.3e}")

print("\n=== 2. REVERSIBILITÄT & 3. LANGZEIT (100k) & 4. BIT-IDENTITÄT ===")
oxf, oyf, ozf, _ = run_cpp(y0i, 1600, 8, 1)
oxb, oyb, ozb, _ = run_cpp([int(oxf[-1]), int(oyf[-1]), int(ozf[-1])], 1600, 8, -1)
rev_uq = np.linalg.norm([oxb[-1]/SCALE-1, oyb[-1]/SCALE-1, ozb[-1]/SCALE-1])
f_rk = solve_ivp(lorenz_f, (0, t_end), y0, method="RK45", rtol=1e-6, atol=1e-6)
b_rk = solve_ivp(lorenz_f, (t_end, 0), f_rk.y[:, -1], method="RK45", rtol=1e-6, atol=1e-6)
print(f"Rückkehr-Fehler RK45 vs UQ : {np.linalg.norm(b_rk.y[:,-1]-y0):.3e} vs {rev_uq:.3e}")

oxl, oyl, ozl, dtl = run_cpp(y0i, 100000, 8, 1)
zl = ozl / SCALE
rmax = np.max(np.sqrt((oxl/SCALE)**2 + (oyl/SCALE)**2 + zl**2))
print(f"100k Schritte Zeit / r_max : {dtl*1000:.2f} ms / {rmax:.2f} | <z>={np.mean(zl):.2f}, std={np.std(zl):.2f}")

px, py, pz = y0i
for _ in range(1600): px, py, pz = py_step(px, py, pz, 8)
print(f"Bit-Differenz Py vs C++128 : {abs(px-int(oxf[-1])) + abs(py-int(oyf[-1])) + abs(pz-int(ozf[-1]))} LSB")
