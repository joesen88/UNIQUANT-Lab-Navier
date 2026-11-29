import time
import numpy as np
from scipy.integrate import solve_ivp

# UNIQUANT Zeitquantum q = 75/1012 s
Q_NUM, Q_DEN = 75, 1012
SCALE = 10**12  # 128-Bit-sichere Festkomma-Skalierung

def lorenz_float(t, state):
    x, y, z = state
    return [10.0 * (y - x), x * (28.0 - z) - y, x * y - (8.0 / 3.0) * z]

def lorenz_rhs_int(x_int, y_int, z_int):
    dx = 10 * (y_int - x_int)
    dy = (x_int * (28 * SCALE - z_int)) // SCALE - y_int
    dz = (x_int * y_int) // SCALE - (8 * z_int) // 3
    return dx, dy, dz

def step_uniquant_rk4(x, y, z, sub_div=8):
    dt_num = Q_NUM
    dt_den = Q_DEN * sub_div

    k1 = lorenz_rhs_int(x, y, z)
    k2 = lorenz_rhs_int(
        x + (k1[0] * dt_num) // (2 * dt_den),
        y + (k1[1] * dt_num) // (2 * dt_den),
        z + (k1[2] * dt_num) // (2 * dt_den),
    )
    k3 = lorenz_rhs_int(
        x + (k2[0] * dt_num) // (2 * dt_den),
        y + (k2[1] * dt_num) // (2 * dt_den),
        z + (k2[2] * dt_num) // (2 * dt_den),
    )
    k4 = lorenz_rhs_int(
        x + (k3[0] * dt_num) // dt_den,
        y + (k3[1] * dt_num) // dt_den,
        z + (k3[2] * dt_num) // dt_den,
    )

    nx = x + ((k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0]) * dt_num) // (6 * dt_den)
    ny = y + ((k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1]) * dt_num) // (6 * dt_den)
    nz = z + ((k1[2] + 2 * k2[2] + 2 * k3[2] + k4[2]) * dt_num) // (6 * dt_den)
    return nx, ny, nz

if __name__ == "__main__":
    sub_div = 8   # dt = (75/1012) / 8 s ≈ 0.00926 s
    steps = 1600  # t_end ≈ 14.82 s
    t_end = steps * (Q_NUM / (Q_DEN * sub_div))
    t_eval = np.linspace(0, t_end, steps + 1)
    y0 = [1.0, 1.0, 1.0]

    # 1. Ground Truth (DOP853)
    ref = solve_ivp(
        lorenz_float, (0, t_end), y0, method="DOP853", t_eval=t_eval, rtol=1e-13, atol=1e-13
    )

    # 2. Standard Baseline (RK45)
    t0 = time.perf_counter()
    rk45 = solve_ivp(
        lorenz_float, (0, t_end), y0, method="RK45", t_eval=t_eval, rtol=1e-6, atol=1e-6
    )
    time_rk45 = time.perf_counter() - t0

    # 3. UNIQUANT Integer Solver
    t0 = time.perf_counter()
    xi, yi, zi = int(y0[0] * SCALE), int(y0[1] * SCALE), int(y0[2] * SCALE)
    uq_traj = np.zeros((3, steps + 1))
    uq_traj[:, 0] = y0

    for s in range(1, steps + 1):
        xi, yi, zi = step_uniquant_rk4(xi, yi, zi, sub_div=sub_div)
        uq_traj[:, s] = [xi / SCALE, yi / SCALE, zi / SCALE]
    time_uq = time.perf_counter() - t0

    # 4. Auswertung
    rmse_rk45 = np.sqrt(np.mean((ref.y - rk45.y) ** 2))
    rmse_uq = np.sqrt(np.mean((ref.y - uq_traj) ** 2))

    print(f"SciPy RK45       | Zeit: {time_rk45:.6f}s | RMSE: {rmse_rk45:.3e}")
    print(f"UNIQUANT Python  | Zeit: {time_uq:.6f}s | RMSE: {rmse_uq:.3e}")
    print(f"Endzustand UQ    | x={xi/SCALE:.6f}, y={yi/SCALE:.6f}, z={zi/SCALE:.6f}")
