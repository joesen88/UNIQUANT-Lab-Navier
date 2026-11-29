from lattice3d_1512_simulator import AXES_13, flip_cell_1512

def run_3d_channel(Nx=16, Ny=7, Nz=5, steps=60):
    grid = {}
    for x in range(Nx):
        for y in range(Ny):
            for z in range(Nz):
                sal = 120 if x < 3 else 10
                grid[(x, y, z)] = (128, [32]*13, [32]*13, 0, [0]*13, [0]*13,
                                   sal, [sal//4]*13, [sal//4]*13, 0, [0]*13, [0]*13)
    N0 = sum(v[0] + sum(v[1]) + sum(v[2]) for v in grid.values())
    S0 = sum(v[6] + sum(v[7]) + sum(v[8]) for v in grid.values())
    for _ in range(steps):
        nxt = {k: [0, [0]*13, [0]*13, 0, [0]*13, [0]*13, 0, [0]*13, [0]*13, 0, [0]*13, [0]*13] for k in grid}
        for (x, y, z), st in grid.items():
            (g0, gp, gn, r0, rp, rn), (gs0, gsp, gsn, rs0, rsp, rsn) = flip_cell_1512(*st, Fx=2)
            nxt[(x, y, z)][0], nxt[(x, y, z)][3] = g0, r0
            nxt[(x, y, z)][6], nxt[(x, y, z)][9] = gs0, rs0
            for a, (cx, cy, cz) in enumerate(AXES_13):
                for sgn, val, sval, rval, rsval, idx in ((1, gp[a], gsp[a], rp[a], rsp[a], 1), (-1, gn[a], gsn[a], rn[a], rsn[a], 2)):
                    nx, ny, nz = (x + sgn * cx) % Nx, y + sgn * cy, z + sgn * cz
                    if 0 <= ny < Ny and 0 <= nz < Nz:
                        nxt[(nx, ny, nz)][idx][a], nxt[(nx, ny, nz)][idx + 3][a] = val, rval
                        nxt[(nx, ny, nz)][idx + 6][a], nxt[(nx, ny, nz)][idx + 9][a] = sval, rsval
                    else:
                        opp = 3 - idx
                        nxt[(x, y, z)][opp][a], nxt[(x, y, z)][opp + 3][a] = val, rval
                        nxt[(x, y, z)][opp + 6][a], nxt[(x, y, z)][opp + 9][a] = sval, rsval
        grid = {k: tuple(v) for k, v in nxt.items()}
    N1 = sum(v[0] + sum(v[1]) + sum(v[2]) for v in grid.values())
    S1 = sum(v[6] + sum(v[7]) + sum(v[8]) for v in grid.values())
    R_N = sum(v[3] + sum(v[4]) + sum(v[5]) for v in grid.values())
    R_S = sum(v[9] + sum(v[10]) + sum(v[11]) for v in grid.values())
    prof = [sum(c * (grid[(Nx//2, y, Nz//2)][1][a] - grid[(Nx//2, y, Nz//2)][2][a]) for a, (c, _, _) in enumerate(AXES_13)) for y in range(Ny)]
    print(f"3D-Kanal ({Nx}x{Ny}x{Nz}, {steps} Schritte): dN={N1-N0} (R_N={R_N}), dS={S1-S0} (R_S={R_S})")
    print("Laminares Querprofil u_x(y) von Wand zu Wand:", prof)

if __name__ == "__main__":
    run_3d_channel()
