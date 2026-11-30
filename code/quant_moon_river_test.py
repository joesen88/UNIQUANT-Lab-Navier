#!/usr/bin/env python3
"""quant_moon_river_test.py - Mond-Anziehung (kern13.py, Step02) & 3-Binnenfluesse-Test in Um/q^2."""
from fractions import Fraction
import math

Q_SEC = Fraction(75, 1012)
UM_M = Fraction(13, 1000)
G_UM_Q2 = Fraction(980665, 100000) * (Q_SEC ** 2) / UM_M
NU_UM2_Q = Fraction(1, 1000000) * Q_SEC / (UM_M ** 2)

# Exakte Mond-Anziehung aus kern13.py (uni(): 1.5 * GM_Mond * Re / d_Mond^3) in Um/q^2
RE_M = Fraction(63710088, 10)
GM_MOON = Fraction(49028, 10000) * (10 ** 12)
D_MOON = Fraction(3844, 10) * (10 ** 7)
A_MOON_SI = Fraction(3, 2) * GM_MOON * RE_M / (D_MOON ** 3)
A_MOON_UM_Q2 = A_MOON_SI * (Q_SEC ** 2) / UM_M

def river(name, B_m, H_m, s_num, s_den, Q_m3s, az_deg):
    B_um = Fraction(B_m).limit_denominator(10**6) / UM_M
    H_um = Fraction(H_m).limit_denominator(10**6) / UM_M
    S = Fraction(s_num, s_den)
    Q_uni = Fraction(Q_m3s).limit_denominator(10**6) * Q_SEC / (UM_M ** 3)
    az = math.radians(az_deg)
    return {"name": name, "B": B_um, "H": H_um, "S": S, "Q_uni": Q_uni, "Q": Q_m3s,
            "cN": Fraction(math.cos(az)).limit_denominator(10**9),
            "cE": Fraction(math.sin(az)).limit_denominator(10**9)}

# Drei gezeitenfreie Binnenfluesse mit unterschiedlichen Richtungen (NNW, OSO, N)
rhein = river("Rhein (Kaub-Koeln, NNW)", 420, "5.2", 18, 100000, 2150, 345)
donau = river("Donau (Passau-Linz, OSO)", 260, "4.8", 35, 100000, 1450, 110)
weser = river("Weser (Minden-Bremen, N)", 180, "3.6", 22, 100000, 380, 355)

raw = lambda r: G_UM_Q2 * r["S"] * r["B"] * (r["H"] ** 3) / NU_UM2_Q
k_lin = rhein["Q_uni"] / raw(rhein)

# Zusatzkraft (a_N, a_E) aus Rhein + Donau, danach blinder Test an der Weser
res_a = lambda r: (r["Q_uni"] / (k_lin * r["B"] * (r["H"] ** 3) / NU_UM2_Q)) - G_UM_Q2 * r["S"]
b1, b2 = res_a(rhein), res_a(donau)
det = rhein["cN"] * donau["cE"] - rhein["cE"] * donau["cN"]
a_N = (b1 * donau["cE"] - b2 * rhein["cE"]) / det
a_E = (rhein["cN"] * b2 - donau["cN"] * b1) / det

print(f"Mond-Gezeitenkraft (kern13.py): a_Mond = {float(A_MOON_UM_Q2):.4e} Um/q^2 ({float(A_MOON_SI):.2e} m/s^2)")
print(f"Erdschwere g                  : g      = {float(G_UM_Q2):.4e} Um/q^2")
print(f"Ermittelte Zusatzkraft        : a_Nord = {float(a_N):+.4e} Um/q^2, a_Ost = {float(a_E):+.4e} Um/q^2\n")
for r in (rhein, donau, weser):
    q0 = float(k_lin * raw(r) * (UM_M ** 3) / Q_SEC)
    a_eff = G_UM_Q2 * r["S"] + a_N * r["cN"] + a_E * r["cE"] + A_MOON_UM_Q2 * r["cE"]
    q1 = float(k_lin * a_eff * r["B"] * (r["H"] ** 3) / NU_UM2_Q * (UM_M ** 3) / Q_SEC)
    print(f"{r['name']:26s} | Obs={r['Q']:6.0f} | Basis={q0:7.1f} ({100*(q0-r['Q'])/r['Q']:+6.1f}%) | Mit Kraft+Mond={q1:7.1f} ({100*(q1-r['Q'])/r['Q']:+6.1f}%)")
