import ctypes, os

lib = ctypes.CDLL(os.path.abspath("code/libnavier_256_5k.so"))
lib.init_256.argtypes = (ctypes.c_int,)*3
lib.init_256.restype = ctypes.c_void_p
lib.run_chunk_256.argtypes = (ctypes.c_void_p,) + (ctypes.c_int,)*4
lib.run_chunk_256.restype = ctypes.c_float
lib.get_mass_256.argtypes = (ctypes.c_void_p, ctypes.c_int)
lib.get_mass_256.restype = ctypes.c_uint64

nx, ny, nz = 280, 280, 280
nc = nx * ny * nz
ctx = lib.init_256(nx, ny, nz)
assert ctx, "VRAM Allokation fehlgeschlagen!"
m0 = lib.get_mass_256(ctx, 0)
print(f"3D Mega-Gitter: {nx}x{ny}x{nz} = {nc:,d} Zellen | VRAM: {nc*27*16/1e9:.2f} GB")

tot_ms = 0.0
for b in range(1, 21):  # 20 x 100 = 2.000 Steps (~43.9 Mrd 3D-Updates)
    tot_ms += lib.run_chunk_256(ctx, nx, ny, nz, 100)
    if b % 5 == 0:
        st = b * 100
        mlups = ((nc * st) / 1e6) / (tot_ms / 1000.0)
        print(f"Step {st:4d}/2000 | {tot_ms/1000:6.2f} s | {mlups:6.1f} MLUPS")

m1 = lib.get_mass_256(ctx, 1)
print(f"\nFERTIG: 43.9 Mrd 3D-Zellen-Updates in {tot_ms/1000:.2f} s | Massen-Drift: {int(m1) - int(m0)} LSB")
