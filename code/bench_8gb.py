import ctypes, os
import numpy as np

lib = ctypes.CDLL(os.path.abspath("code/liblorenz_8gb.so"))
lib.alloc_8g.argtypes = (ctypes.c_int64,)
lib.alloc_8g.restype = ctypes.c_void_p
lib.step_8g_run.argtypes = (ctypes.c_void_p, ctypes.c_int64, ctypes.c_int, ctypes.c_int)
lib.step_8g_run.restype = ctypes.c_float
lib.free_8g.argtypes = (ctypes.c_void_p, ctypes.POINTER(ctypes.c_int64))

n_traj = 165_000_000  # 165 Mio x 48 Bytes = 7.92 GB VRAM
ptr = lib.alloc_8g(n_traj)
assert ptr, "VRAM Allokation fehlgeschlagen!"
print(f"VRAM belegt: {n_traj * 48 / 1e9:.2f} GB ({n_traj:,d} parallele 128-Bit-Welten)")

tot_ms = 0.0
for b in range(1, 13):  # 12 x 50 Steps = 600 Steps pro Partikel (~100 Mrd Steps)
    ms = lib.step_8g_run(ptr, n_traj, 50, 8)
    tot_ms += ms
    done = b * 50 * n_traj
    print(f"Batch {b:2d}/12 | {done/1e9:5.1f} Mrd Steps | {tot_ms/1000:5.2f} s | {(done/1e9)/(tot_ms/1000):.2f} GSteps/s")

z0 = ctypes.c_int64()
lib.free_8g(ptr, ctypes.byref(z0))
print(f"VRAM sauber freigegeben | Partikel-0 z = {z0.value / 1e12:.6f}")
