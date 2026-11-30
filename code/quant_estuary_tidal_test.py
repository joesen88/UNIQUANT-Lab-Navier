#!/usr/bin/env python3
"""quant_estuary_tidal_test.py - 1:1 Vergleich dreier Nordsee-Tideaestuare (Elbe, Weser, Ems) in UNI-Einheiten."""
from fractions import Fraction
import math

Q_SEC = Fraction(75, 1012)
UM_M = Fraction(13, 1000)
G_UM_Q2 = Fraction(980665, 100000) * (Q_SEC ** 2) / UM_M
NU_UM2_Q = Fraction(1, 1000000) * Q_SEC / (UM_M ** 2)
A_MOON_UM_Q2 = Fraction(3, 2) * (Fraction(49028, 10000) * 10**12) * Fraction(63710088, 10) / ((Fraction(3844, 10) * 10**7) ** 3) * (Q_SEC ** 2) / UM_M

def estuary(name, L_m, B_m, H_m, tide_hub_m, Q_flut_m3s, az_deg):
    L_um = Fraction(L_m) / UM_M
    B_um = Fraction(B_m) / UM_M
    H_um = Fraction(H_m).limit_denominator(10**6) / UM_M
    dH_um = Fraction(tide_hub_m).limit_denominator(10**6) / UM_M
    # Tidegefaelle S_tide = (dH / 2) / L aus dem Meeres-Tidehub
    S_tide = (dH_um / 2) / L_um
    Q_uni = Fraction(Q_flut_m3s) * Q_SEC / (UM_M ** 3)
    az = math.radians(az_deg)
    return {"name": name, "B": B_um, "H": H_um, "S": S_tide, "Q_uni": Q_uni, "Q": Q_flut_m3s,
            "cN": Fraction(math.cos(az)).limit_denominator(10**9),
            "cE": Fraction(math.sin(az)).limit_denominator(10**9)}

# Drei vergleichbare Nordsee-Tideaestuare (mittlerer Flutstrom bei ~25-60 km Kuestenabstand)
elbe = estuary("Unterelbe (Osteriff-Kollmar)", 37260, 1250, "11.5", "3.0", 4800, 310)
weser = estuary("Unterweser (Nordenham-Brake)", 35000, 620, "10.2", "3.6", 2950, 350)
ems = estuary("Unterems (Emden-Leerort)", 32000, 380, "7.8", "3.2", 1150, 285)

# Rein linearer Tide-Durchfluss: Q_lin = k_tide * g * S_tide * B * H^3 / nu
raw = lambda r: G_UM_Q2 * r["S"] * r["B"] * (r["H"] ** 3) / NU_UM2_Q
k_tide = elbe["Q_uni"] / raw(elbe)

# Zusatzkraft (a_N, a_E) aus Unterelbe + Unterweser -> blinder Test an der Unterems
res_a = lambda r: (r["Q_uni"] / (k_tide * r["B"] * (r["H"] ** 3) / NU_UM2_Q)) - G_UM_Q2 * r["S"]
b1, b2 = res_a(elbe), res_a(weser)
det = elbe["cN"] * weser["cE"] - elbe["cE"] * weser["cN"]
a_N = (b1 * weser["cE"] - b2 * elbe["cE"]) / det
a_E = (elbe["cN"] * b2 - weser["cN"] * b1) / det

print(f"Mond-Direktzug : {float(A_MOON_UM_Q2):.4e} Um/q^2 | Erdschwere g : {float(G_UM_Q2):.4e} Um/q^2")
print(f"Aestuar-Kraft  : a_Nord = {float(a_N):+.4e} Um/q^2, a_Ost = {float(a_E):+.4e} Um/q^2\n")
for r in (elbe, weser, ems):
    q0 = float(k_tide * raw(r) * (UM_M ** 3) / Q_SEC)
    a_eff = G_UM_Q2 * r["S"] + a_N * r["cN"] + a_E * r["cE"] + A_MOON_UM_Q2 * r["cE"]
    q1 = float(k_tide * a_eff * r["B"] * (r["H"] ** 3) / NU_UM2_Q * (UM_M ** 3) / Q_SEC)
    print(f"{r['name']:30s} | Obs={r['Q']:5.0f} | Basis={q0:7.1f} ({100*(q0-r['Q'])/r['Q']:+6.1f}%) | Mit Kraft={q1:7.1f} ({100*(q1-r['Q'])/r['Q']:+6.1f}%)")
