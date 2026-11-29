import ctypes, os
import numpy as np

lib_gpu = ctypes.CDLL(os.path.abspath("code/liblorenz_cuda.so"))
p64 = np.ctypeslib.ndpointer(dtype=np.int64, flags="C_CONTIGUOUS")
lib_gpu.run_cuda_lorenz.argtypes = (ctypes.c_int, ctypes.c_int, ctypes.c_int, p64)
lib_gpu.run_cuda_lorenz.restype = ctypes.c_float

n_traj, steps = 100_000, 10_000
hz = np.zeros(n_traj, dtype=np.int64)
_ = lib_gpu.run_cuda_lorenz(1024, 10, 8, hz) # GPU Warmup

ms = lib_gpu.run_cuda_lorenz(n_traj, steps, 8, hz)
gsteps = ((n_traj * steps) / 1e9) / (ms / 1000.0)
print(f"CUDA GPU (100k x 10k = 1 Mrd Steps) | {ms:6.2f} ms ({gsteps:.2f} GSteps/s)")
print(f"Ensemble <z> = {np.mean(hz / 1e12):.4f} | std(z) = {np.std(hz / 1e12):.4f}")

lib_cpu = ctypes.CDLL(os.path.abspath("code/liblorenz_omp.so"))
pdbl = np.ctypeslib.ndpointer(dtype=np.float64, flags="C_CONTIGUOUS")
lib_cpu.run_ensemble.argtypes = (ctypes.c_int, ctypes.c_int, ctypes.c_int, pdbl)
cz = np.zeros(10_000, dtype=np.float64)
lib_cpu.run_ensemble(10_000, steps, 8, cz)
max_diff = np.max(np.abs(hz[:10_000] - np.round(cz * 1e12).astype(np.int64)))
print(f"CPU vs. CUDA Bit-Differenz (10k)    : {max_diff} LSB (0 = bitgenau identisch)")
