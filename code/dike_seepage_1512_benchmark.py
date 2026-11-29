def round_damped(z, b_den=100):
    den = 1512 * b_den
    g = (z + den // 2) // den
    return g, z - den * g

def run_river_dike(n=30, steps=400):
    fp = [320 if i < 10 else 180 for i in range(n)]
    fn = [320 if i < 10 else 180 for i in range(n)]
    rp, rn = [0 for _ in range(n)], [0 for _ in range(n)]
    b_num = [2 if 10 <= i < 20 else 100 for i in range(n)]
    tot0 = 1512 * 100 * sum(fp[i] + fn[i] for i in range(n))
    for _ in range(steps):
        for a, v in ((fp,320),(fn,320),(rp,0),(rn,0)): a.__setitem__(0, v)
        fp[-1], fn[-1], rp[-1], rn[-1] = 180, 180, 0, 0
        nfp, nfn, nrp, nrn =[0 for _ in range(n)],[0 for _ in range(n)],[0 for _ in range(n)],[0 for _ in range(n)]
        for i in range(n):
            N, m, bn = fp[i] + fn[i], fp[i] - fn[i], b_num[i]
            g1, r1 = round_damped(100 * (108 * (fn[i] - fp[i]) + 7 * 108 * N) + bn * 7 * 108 * m + rp[i])
            g2, r2 = round_damped(100 * (108 * (fp[i] - fn[i]) + 7 * 108 * N) - bn * 7 * 108 * m + rn[i])
            if i + 1 < n: nfp[i + 1], nrp[i + 1] = g1, r1
            else: nfn[i], nrn[i] = g1, r1
            if i - 1 >= 0: nfn[i - 1], nrn[i - 1] = g2, r2
            else: nfp[i], nrp[i] = g2, r2
        fp, fn, rp, rn = nfp, nfn, nrp, nrn
    tot1 = 1512 * 100 * sum(fp[i] + fn[i] for i in range(n)) + sum(rp) + sum(rn)
    head = [(fp[i] + fn[i]) // 2 for i in range(0, n, 3)]
    flux = [fp[i] - fn[i] for i in range(0, n, 3)]
    print(f"Fluss-Deich-Bilanzfehler: {tot1 - tot0} (0 = exakt)")
    print("Wasserstand (Fluss -> Deich -> Polder):", head)
    print("Sickerfluss  (Fluss -> Deich -> Polder):", flux)

if __name__ == "__main__":
    run_river_dike()
