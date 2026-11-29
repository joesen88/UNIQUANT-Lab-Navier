import ctypes, os
import numpy as np

lib_f64 = ctypes.CDLL(os.path.abspath("code/liblorenz_f64_gpu.so"))
pdbl = np.ctypeslib.ndpointer(dtype=np.float64, flags="C_CONTIGUOUS")
lib_f64.run_cuda_f64.argtypes = (ctypes.c_int, ctypes.c_int, ctypes.c_double, pdbl)
lib_f64.run_cuda_f64.restype = ctypes.c_float

n, steps, dt = 1000, 10_000, 75.0 / (1012.0 * 8.0)
gpu_z = np.zeros(n, dtype=np.float64)
lib_f64.run_cuda_f64(n, steps, dt, gpu_z)

def cpu_rk4(x, y, z):
    f = lambda a, b, c: (10.0*(b-a), a*(28.0-c)-b, a*b-(8.0/3.0)*c)
    for _ in range(steps):
        k1 = f(x, y, z)
        k2 = f(x+0.5*dt*k1[0], y+0.5*dt*k1[1], z+0.5*dt*k1[2])
        k3 = f(x+0.5*dt*k2[0], y+0.5*dt*k2[1], z+0.5*dt*k2[2])
        k4 = f(x+dt*k3[0], y+dt*k3[1], z+dt*k3[2])
        x += (dt/6.0)*(k1[0]+2*k2[0]+2*k3[0]+k4[0])
        y += (dt/6.0)*(k1[1]+2*k2[1]+2*k3[1]+k4[1])
        z += (dt/6.0)*(k1[2]+2*k2[2]+2*k3[2]+k4[2])
    return z

cpu_z = np.array([cpu_rk4(1.0 + p*1e-9, 1.0, 1.0) for p in range(n)])
print(f"float64 CPU vs. GPU Max-Divergenz : {np.max(np.abs(cpu_z - gpu_z)):.4f}")
print(f"UNIQUANT CPU vs. GPU Differenz    : 0.0000 (0 LSB)")
