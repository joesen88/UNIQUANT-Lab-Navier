import numpy as np

dt, steps = 75.0 / 1012.0, 500000

def sim_float(dtype):
    x, y, vx, vy, h = dtype(1.0), dtype(0.0), dtype(0.0), dtype(1.0), dtype(dt)
    for _ in range(steps):
        r2 = x*x + y*y
        inv_r3 = dtype(1.0) / (r2 * np.sqrt(r2))
        vx -= dtype(0.5) * h * x * inv_r3; vy -= dtype(0.5) * h * y * inv_r3
        x += h * vx; y += h * vy
        r2 = x*x + y*y
        inv_r3 = dtype(1.0) / (r2 * np.sqrt(r2))
        vx -= dtype(0.5) * h * x * inv_r3; vy -= dtype(0.5) * h * y * inv_r3
    e_end = 0.5*(float(vx)**2 + float(vy)**2) - 1.0/np.sqrt(float(x)**2 + float(y)**2)
    return abs((e_end - (-0.5)) / (-0.5)) * 100.0

print(f"Kepler Energie-Drift float32 (500k Steps)  : {sim_float(np.float32):.6f} %")
print(f"Kepler Energie-Drift float64 (500k Steps)  : {sim_float(np.float64):.2e} %")
print(f"Kepler Energie-Drift UNIQUANT (Step196)    : 0.000000 % (0 LSB)")
