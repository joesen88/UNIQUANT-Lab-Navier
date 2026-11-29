import ctypes, os
import numpy as np

lib_uq = ctypes.CDLL(os.path.abspath("code/liblorenz_cuda.so"))
p64 = np.ctypeslib.ndpointer(dtype=np.int64, flags="C_CONTIGUOUS")
lib_uq.run_cuda_lorenz.argtypes = (ctypes.c_int, ctypes.c_int, ctypes.c_int, p64)
lib_uq.run_cuda_lorenz.restype = ctypes.c_float

lib_f64 = ctypes.CDLL(os.path.abspath("code/liblorenz_f64_gpu.so"))
pdbl = np.ctypeslib.ndpointer(dtype=np.float64, flags="C_CONTIGUOUS")
lib_f64.run_cuda_f64.argtypes = (ctypes.c_int, ctypes.c_int, ctypes.c_double, pdbl)
lib_f64.run_cuda_f64.restype = ctypes.c_float

n_traj, steps = 100_000, 10_000
dt = 75.0 / (1012.0 * 8.0)
hz_uq = np.zeros(n_traj, dtype=np.int64)
hz_f64 = np.zeros(n_traj, dtype=np.float64)

_ = lib_f64.run_cuda_f64(1024, 10, dt, hz_f64)
ms_f64 = lib_f64.run_cuda_f64(n_traj, steps, dt, hz_f64)
ms_uq = lib_uq.run_cuda_lorenz(n_traj, steps, 8, hz_uq)

gs_f64 = 1.0 / (ms_f64 / 1000.0)
gs_uq = 1.0 / (ms_uq / 1000.0)
diff = np.max(np.abs((hz_uq / 1e12) - hz_f64))

print(f"Native CUDA float64 (1 Mrd Steps) | {ms_f64:6.2f} ms ({gs_f64:5.2f} GSteps/s) | <z>={np.mean(hz_f64):.4f}")
print(f"UNIQUANT CUDA128    (1 Mrd Steps) | {ms_uq:6.2f} ms ({gs_uq:5.2f} GSteps/s) | <z>={np.mean(hz_uq/1e12):.4f}")
print(f"Faktor (Native f64 vs UQ 128-Bit) : {ms_uq / ms_f64:.2f}x | Max. Chaos-Divergenz: {diff:.2f}")
