import ctypes, os, time
import numpy as np

lib = ctypes.CDLL(os.path.abspath("code/liblorenz_omp.so"))
p_dbl = np.ctypeslib.ndpointer(dtype=np.float64, flags="C_CONTIGUOUS")
lib.run_ensemble.argtypes = (ctypes.c_int, ctypes.c_int, ctypes.c_int, p_dbl)
lib.run_ensemble.restype = ctypes.c_int

n_traj, steps = 10_000, 10_000
out_z = np.zeros(n_traj, dtype=np.float64)

t0 = time.perf_counter()
threads = lib.run_ensemble(n_traj, steps, 8, out_z)
dt = time.perf_counter() - t0

tot_m = (n_traj * steps) / 1e6
print(f"OpenMP Threads : {threads} Kerne")
print(f"Gesamt-Schritte: {n_traj * steps:,d} ({n_traj:,d} Trajektorien x {steps:,d} Steps)")
print(f"Laufzeit       : {dt:.4f} s ({tot_m / dt:.1f} MSteps/s)")
print(f"Ensemble <z>   : {np.mean(out_z):.4f} | std(z)={np.std(out_z):.4f}")
