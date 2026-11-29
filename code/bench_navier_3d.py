import ctypes, os
import numpy as np

lib = ctypes.CDLL(os.path.abspath("code/libnavier_3d_1512.so"))
p64 = np.ctypeslib.ndpointer(dtype=np.int64, flags="C_CONTIGUOUS")
lib.run_d3q27_gpu.argtypes = (ctypes.c_int,)*4 + (p64,)
lib.run_d3q27_gpu.restype = ctypes.c_float

nx, ny, nz, steps = 128, 128, 128, 1000
n_cells = nx * ny * nz
wt = np.array((64, 16,16,16,16,16,16, 4,4,4,4,4,4,4,4,4,4,4,4, 1,1,1,1,1,1,1,1), dtype=np.int64)

# Exaktes 1512-Gitter initialisieren + 3D-Störung (Wirbelimpuls) einprägen
rho0 = 216 * 10**9
f = np.outer(wt, np.full(n_cells, rho0 // 216, dtype=np.int64))
f[1, :n_cells//2] += 10**8
f[2, :n_cells//2] -= 10**8
f_flat = f.ravel()
m_init = int(np.sum(f_flat, dtype=object))

ms = lib.run_d3q27_gpu(nx, ny, nz, steps, f_flat)
m_final = int(np.sum(f_flat, dtype=object))
mlups = ((n_cells * steps) / 1e6) / (ms / 1000.0)

print(f"3D D3Q27 Grid        : {nx}x{ny}x{nz} = {n_cells:,d} Zellen ({steps} Steps)")
print(f"GPU Laufzeit / MLUPS : {ms:.2f} ms | {mlups:.1f} MLUPS (128-Bit Exact)")
print(f"Massen-Drift (Delta) : {m_final - m_init} LSB (0 = exakte Konservierung)")
