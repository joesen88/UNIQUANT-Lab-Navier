from lattice3d_1512_simulator import AXES_13, flip_cell_1512

def run_3d_pier(Nx=24, Ny=11, Nz=5, steps=80):
    solid = {(x, y, z) for x in range(Nx) for y in range(Ny) for z in range(Nz)
             if (x - 7) ** 2 + (y - 5) ** 2 <= 4}
    fluid = [(x, y, z) for x in range(Nx) for y in range(Ny) for z in range(Nz)
             if (x, y, z) not in solid]
    grid = {k: (128, [0]*13, [0]*13, 0, [0]*13, [0]*13,
                80 if k[0] < 3 else 10, [0]*13, [0]*13, 0, [0]*13, [0]*13) for k in fluid}
    N0 = sum(v[0] + sum(v[1]) + sum(v[2]) for v in grid.values())
    S0 = sum(v[6] + sum(v[7]) + sum(v[8]) for v in grid.values())
    for _ in range(steps):
        nxt = {k: [0, [0]*13, [0]*13, 0, [0]*13, [0]*13, 0, [0]*13, [0]*13, 0, [0]*13, [0]*13] for k in fluid}
        for (x, y, z), st in grid.items():
            (g0, gp, gn, r0, rp, rn), (gs0, gsp, gsn, rs0, rsp, rsn) = flip_cell_1512(*st, Fx=2)
            nxt[(x, y, z)][0], nxt[(x, y, z)][3], nxt[(x, y, z)][6], nxt[(x, y, z)][9] = g0, r0, gs0, rs0
            for a, (cx, cy, cz) in enumerate(AXES_13):
                for sgn, val, sval, rval, rsval, idx in ((1, gp[a], gsp[a], rp[a], rsp[a], 1), (-1, gn[a], gsn[a], rn[a], rsn[a], 2)):
                    nb = ((x + sgn * cx) % Nx, y + sgn * cy, z + sgn * cz)
                    tgt, slot = (nb, idx) if (0 <= nb[1] < Ny and 0 <= nb[2] < Nz and nb not in solid) else ((x, y, z), 3 - idx)
                    nxt[tgt][slot][a], nxt[tgt][slot + 3][a] = val, rval
                    nxt[tgt][slot + 6][a], nxt[tgt][slot + 9][a] = sval, rsval
        grid = {k: tuple(v) for k, v in nxt.items()}
    N1 = sum(v[0] + sum(v[1]) + sum(v[2]) for v in grid.values())
    S1 = sum(v[6] + sum(v[7]) + sum(v[8]) for v in grid.values())
    R_N = sum(v[3] + sum(v[4]) + sum(v[5]) for v in grid.values())
    R_S = sum(v[9] + sum(v[10]) + sum(v[11]) for v in grid.values())
    ux = lambda x, y: sum(c * (grid[(x, y, 2)][1][a] - grid[(x, y, 2)][2][a]) for a, (c, _, _) in enumerate(AXES_13))
    print(f"3D-Pfeiler: 1512*dN+R_N={1512*(N1-N0)+R_N}, 1512*dS+R_S={1512*(S1-S0)+R_S}")
    print(f"Zustrom u_x(2,5)={ux(2,5)}, Engstelle u_x(7,1)={ux(7,1)}, Nachlauf u_x(11,5)={ux(11,5)}")

if __name__ == "__main__":
    run_3d_pier()
