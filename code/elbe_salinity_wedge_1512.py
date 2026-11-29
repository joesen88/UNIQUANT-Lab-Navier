from pathlib import Path
import numpy as np

GEOM = Path.home() / "PycharmProjects/PythonProject/02-Elbe/Elbe_Blockmodell_Integer_V5/data/quant_native_hydro/geometry.npz"
TICK_PSU = 0.077  # Stufe 2: 77 ppm = 0.077 PSU

def round_1512(z):
    g = (z + 756) // 1512
    return g, z - 1512 * g

def run_elbe_salinity(steps=4000, u_river=-6):
    g = dict(np.load(GEOM, allow_pickle=False))
    x_km = (g["s_center_xi"] - g["s_edge_xi"].item(0)) * (11242217175.0 / 506.0) / 1000.0
    n = len(x_km)
    sp = [6] * n
    sn = [6] * n
    rp = [0] * n
    rn = [0] * n
    for _ in range(steps):
        sp[0], sn[0], rp[0], rn[0] = 286, 286, 0, 0
        sp[-1], sn[-1], rp[-1], rn[-1] = 6, 6, 0, 0
        nsp, nsn, nrp, nrn = [0]*n, [0]*n, [0]*n, [0]*n
        for i in range(n):
            S = sp[i] + sn[i]
            g1, r1 = round_1512(252 * (sn[i] - sp[i]) + 7 * 108 * S + 24 * 108 * u_river + rp[i])
            g2, r2 = round_1512(252 * (sp[i] - sn[i]) + 7 * 108 * S - 24 * 108 * u_river + rn[i])
            if i + 1 < n:
                nsp[i + 1], nrp[i + 1] = g1, r1
            else:
                nsn[i], nrn[i] = g1, r1
            if i - 1 >= 0:
                nsn[i - 1], nrn[i - 1] = g2, r2
            else:
                nsp[i], nrp[i] = g2, r2
        sp, sn, rp, rn = nsp, nsn, nrp, nrn
    psu = np.array([(sp[i] + sn[i]) * 0.5 * TICK_PSU for i in range(n)])
    for name, km in (("Osteriff", 0.5), ("Brunsbuettel", 8.5), ("Brokdorf", 15.0), ("Glueckstadt", 24.5), ("Krautsand", 31.0), ("Kollmar", 36.8)):
        val = float(np.interp(km, x_km, psu))
        print(f"  {name:14s} ({km:4.1f} km): {val:5.2f} PSU")

if __name__ == "__main__":
    run_elbe_salinity()
