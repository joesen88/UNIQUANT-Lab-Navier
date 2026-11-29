import ctypes, os

lib = ctypes.CDLL(os.path.abspath("code/libnavier_256_5k.so"))
lib.init_256.argtypes = (ctypes.c_int,)*3
lib.init_256.restype = ctypes.c_void_p
lib.run_chunk_256.argtypes = (ctypes.c_void_p,) + (ctypes.c_int,)*4
lib.run_chunk_256.restype = ctypes.c_float
lib.get_mass_256.argtypes = (ctypes.c_void_p, ctypes.c_int)
lib.get_mass_256.restype = ctypes.c_uint64

nx, ny, nz = 128, 128, 128
nc = nx * ny * nz
ctx = lib.init_256(nx, ny, nz)
m0 = lib.get_mass_256(ctx, 0)
print(f"Starte 100.000 Steps auf {nx}x{ny}x{nz} ({nc:,d} Zellen | 209.7 Mrd Updates)...")

tot_ms = 0.0
for b in range(1, 101):
    tot_ms += lib.run_chunk_256(ctx, nx, ny, nz, 1000)
    if b % 10 == 0:
        st = b * 1000
        mlups = ((nc * st) / 1e6) / (tot_ms / 1000.0)
        print(f"Step {st:6d}/100000 | {tot_ms/1000:6.2f} s | {mlups:6.1f} MLUPS")

m1 = lib.get_mass_256(ctx, 1)
print(f"\nFERTIG: 100.000 Steps in {tot_ms/1000:.2f} s | Massen-Drift: {int(m1) - int(m0)} LSB")
