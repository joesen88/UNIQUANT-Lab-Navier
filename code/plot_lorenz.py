import matplotlib.pyplot as plt
import numpy as np
from bench_full import cpp, y0i, ref, teval, lf, y0, tend
from scipy.integrate import solve_ivp

t_sp, e_sp, lbl_sp = [], [], []
for m, tol in (("RK45", 1e-4), ("RK45", 1e-6), ("RK45", 1e-9), ("LSODA", 1e-7)):
    import time
    t0 = time.perf_counter()
    sol = solve_ivp(lf, (0, tend), y0, method=m, t_eval=teval, rtol=tol, atol=tol)
    t_sp.append((time.perf_counter() - t0) * 1000)
    e_sp.append(np.sqrt(np.mean((ref.y - sol.y)**2)))
    lbl_sp.append(f"{m} ({tol:.0e})")

t_uq, e_uq = [], []
for sub in (1, 2, 4, 8, 16):
    ox, oy, oz, dt = cpp(y0i, 200*sub, sub, 1)
    tr = np.vstack((np.append(1.0, ox[sub-1::sub]/1e12), np.append(1.0, oy[sub-1::sub]/1e12), np.append(1.0, oz[sub-1::sub]/1e12)))
    t_uq.append(dt * 1000)
    e_uq.append(np.sqrt(np.mean((ref.y - tr)**2)))
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11, 4.5))
ax1.loglog(t_uq, e_uq, "o-", lw=2, label="UNIQUANT C++128 (q/2^k)")
for l, x, y in zip(lbl_sp, t_sp, e_sp):
    ax1.scatter([x], [y], s=70, zorder=5, label=f"SciPy {l}")
ax1.set_title("A. Work-Precision (Lorenz System)")
ax1.set_xlabel("Laufzeit [ms]")
ax1.set_ylabel("RMSE vs. DOP853")
ax1.grid(True, which="both", ls="--", alpha=0.5)
ax1.legend()

ox, oy, oz, _ = cpp(y0i, 16000, 8, 1)
ax2.plot(ox/1e12, oz/1e12, lw=0.4, color="#1f77b4")
ax2.set_title("B. UNIQUANT C++128 Attraktor (16k Schritte)")
ax2.set_xlabel("x")
ax2.set_ylabel("z")
ax2.grid(True, alpha=0.5)

plt.tight_layout()
plt.savefig("fig_lorenz_benchmark.pdf")
print("Gespeichert: fig_lorenz_benchmark.pdf")
