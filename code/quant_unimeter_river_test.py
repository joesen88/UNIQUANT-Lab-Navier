#!/usr/bin/env python3
"""quant_unimeter_river_test.py - Exakte Fraction-Umrechnung (quant_unimeter) & 3-Fluesse-Blindtest (rein linear)."""
from fractions import Fraction
import math

# Exakte Konstanten aus quant_unimeter.py & kern13.py
Q_SEC = Fraction(75, 1012)
LQ_M = Fraction(11242217175, 506)
UM_M = Fraction(13, 1000)
UM_LQ = Fraction(3289, 5621108587500)
assert UM_M / LQ_M == UM_LQ
G_UM_Q2 = Fraction(980665, 100000) * (Q_SEC ** 2) / UM_M
NU_UM2_Q = Fraction(1, 1000000) * Q_SEC / (UM_M ** 2)

def to_uni_river(name, B_m, H_m, slope_num, slope_den, Q_m3s, az_deg):
    B_um = Fraction(B_m).limit_denominator(10**6) / UM_M
    H_um = Fraction(H_m).limit_denominator(10**6) / UM_M
    S = Fraction(slope_num, slope_den)
    Q_uni = Fraction(Q_m3s).limit_denominator(10**6) * Q_SEC / (UM_M ** 3)
    # Step181 Unter-Schall-Schranke (24 * |u_grid| <= 7)
    u_grid = (Q_uni / (B_um * H_um)) / 1000
    assert abs(24 * u_grid) <= 7, f"Step181-Verletzung in {name}"
    az = math.radians(az_deg)
    return {"name": name, "B_um": B_um, "H_um": H_um, "S": S, "Q_uni": Q_uni, "Q_m3s": Q_m3s,
            "cN": Fraction(math.cos(az)).limit_denominator(10**9),
            "cE": Fraction(math.sin(az)).limit_denominator(10**9)}

elbe = to_uni_river("Elbe (Osteriff-Kollmar, NW)", 1250, "11.5", 42, 1000000, 1180, 310)
rhein = to_uni_river("Rhein (Kaub-Koeln, NNW)", 420, "5.2", 18, 100000, 2150, 345)
donau = to_uni_river("Donau (Passau-Linz, OSO)", 260, "4.8", 35, 100000, 1450, 110)

# Rein linearer laminarer Fluss (null u^2): Q_lin = k_lin * g * S * B * H^3 / nu
raw = lambda r: G_UM_Q2 * r["S"] * r["B_um"] * (r["H_um"] ** 3) / NU_UM2_Q
k_lin = elbe["Q_uni"] / raw(elbe)

# Exakte Fraction-Loesung der gerichteten Zusatzkraft (a_N, a_E) aus Elbe + Rhein
res_a = lambda r: (r["Q_uni"] / (k_lin * r["B_um"] * (r["H_um"] ** 3) / NU_UM2_Q)) - G_UM_Q2 * r["S"]
b1, b2 = res_a(elbe), res_a(rhein)
det = elbe["cN"] * rhein["cE"] - elbe["cE"] * rhein["cN"]
a_N = (b1 * rhein["cE"] - b2 * elbe["cE"]) / det
a_E = (elbe["cN"] * b2 - rhein["cN"] * b1) / det

print(f"Exakte Zusatzkraft (Um/q^2): a_Nord = {float(a_N):+.4e}, a_Ost = {float(a_E):+.4e}\n")
for r in (elbe, rhein, donau):
    q0 = float(k_lin * raw(r) * (UM_M ** 3) / Q_SEC)
    a_eff = G_UM_Q2 * r["S"] + a_N * r["cN"] + a_E * r["cE"]
    q1 = float(k_lin * a_eff * r["B_um"] * (r["H_um"] ** 3) / NU_UM2_Q * (UM_M ** 3) / Q_SEC)
    print(f"{r['name']:28s} | Obs={r['Q_m3s']:6.0f} | Basis={q0:7.1f} ({100*(q0-r['Q_m3s'])/r['Q_m3s']:+6.1f}%) | Mit Kraft={q1:7.1f} ({100*(q1-r['Q_m3s'])/r['Q_m3s']:+6.1f}%)")
