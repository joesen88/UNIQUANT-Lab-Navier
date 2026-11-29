AXES_13 = [
    (1, 0, 0), (0, 1, 0), (0, 0, 1),
    (1, 1, 0), (1, -1, 0), (1, 0, 1), (1, 0, -1), (0, 1, 1), (0, 1, -1),
    (1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1),
]
WEIGHTS_13 = [16, 16, 16, 4, 4, 4, 4, 4, 4, 1, 1, 1, 1]

def round_1512(z):
    g = (z + 756) // 1512
    return g, z - 1512 * g

def flip_cell_1512(f0, f_pos, f_neg, R0, R_pos, R_neg, s0, s_pos, s_neg, Rs0, Rs_pos, Rs_neg, Fx=0):
    N = f0 + sum(f_pos) + sum(f_neg)
    S = s0 + sum(s_pos) + sum(s_neg)
    mx = sum(c * (fp - fn) for (c, _, _), fp, fn in zip(AXES_13, f_pos, f_neg))
    my = sum(c * (fp - fn) for (_, c, _), fp, fn in zip(AXES_13, f_pos, f_neg))
    mz = sum(c * (fp - fn) for (_, _, c), fp, fn in zip(AXES_13, f_pos, f_neg))
    g0, r0_n = round_1512(7 * 64 * N + R0)
    gs0, rs0_n = round_1512(7 * 64 * S + Rs0)
    gp, gn, rp_n, rn_n = [], [], [], []
    gsp, gsn, rsp_n, rsn_n = [], [], [], []
    for (cx, cy, cz), W, fp, fn, rp, rn, sp, sn, rsp, rsn in zip(
            AXES_13, WEIGHTS_13, f_pos, f_neg, R_pos, R_neg, s_pos, s_neg, Rs_pos, Rs_neg):
        cm = cx * mx + cy * my + cz * mz
        cF = cx * Fx
        g1, r1 = round_1512(108 * (fn - fp) + 7 * W * N + 24 * W * cm + 21 * W * cF + rp)
        g2, r2 = round_1512(108 * (fp - fn) + 7 * W * N - 24 * W * cm - 21 * W * cF + rn)
        gp.append(g1); gn.append(g2); rp_n.append(r1); rn_n.append(r2)
        gs1, rs1 = round_1512(252 * (sn - sp) + 7 * W * S + rsp)
        gs2, rs2 = round_1512(252 * (sp - sn) + 7 * W * S + rsn)
        gsp.append(gs1); gsn.append(gs2); rsp_n.append(rs1); rsn_n.append(rs2)
    return (g0, gp, gn, r0_n, rp_n, rn_n), (gs0, gsp, gsn, rs0_n, rsp_n, rsn_n)

if __name__ == "__main__":
    f0, fp, fn = 200, [40]*13, [35]*13
    s0, sp, sn = 50, [12]*13, [8]*13
    R0, Rp, Rn = 0, [0]*13, [0]*13
    Rs0, Rsp, Rsn = 0, [0]*13, [0]*13
    N_init = f0 + sum(fp) + sum(fn)
    S_init = s0 + sum(sp) + sum(sn)
    for step in range(25):
        (f0, fp, fn, R0, Rp, Rn), (s0, sp, sn, Rs0, Rsp, Rsn) = flip_cell_1512(
            f0, fp, fn, R0, Rp, Rn, s0, sp, sn, Rs0, Rsp, Rsn, Fx=1)
    assert 1512 * (f0 + sum(fp) + sum(fn)) + (R0 + sum(Rp) + sum(Rn)) == 1512 * N_init
    assert 1512 * (s0 + sum(sp) + sum(sn)) + (Rs0 + sum(Rsp) + sum(Rsn)) == 1512 * S_init
    assert all(-756 <= r < 756 for r in [R0, Rs0] + Rp + Rn + Rsp + Rsn)
    print(f"25 Schritte exakt: N={N_init}, S={S_init}, Rest-Bounds=[-756, 756) OK!")
