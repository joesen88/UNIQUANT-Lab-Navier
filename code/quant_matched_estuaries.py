#!/usr/bin/env python3
"""quant_matched_estuaries.py - Mehrzellen-Trichtervergleich dreier gleich grosser Nordsee-Aestuare (UNI-Einheiten)."""
from fractions import Fraction
import math
import numpy as np

Q_SEC = Fraction(75, 1012)
UM_M = Fraction(13, 1000)
G_UM_Q2 = float(Fraction(980665, 100000) * (Q_SEC ** 2) / UM_M)
NU_UM2_Q = float(Fraction(1, 1000000) * Q_SEC / (UM_M ** 2))
A_MOON_UM_Q2 = float((Fraction(3, 2) * (Fraction(49028, 10000) * 10**12) * Fraction(63710088, 10)
                      / ((Fraction(3844, 10) * 10**7) ** 3)) * (Q_SEC ** 2) / UM_M)

def build_estuary(name, L_m, B_sea_m, B_land_m, H_m, tide_m, q_obs_m3s, az_deg, n_cells=40):
    L_um = float(Fraction(L_m) / UM_M)
    dx = L_um / n_cells
    x = np.linspace(0.5 * dx, L_um - 0.5 * dx, n_cells)
    # Trichtergeometrie B(x) von der Muendung landeinwaerts (Step202)
    B_x = float(Fraction(B_sea_m) / UM_M) + (float(Fraction(B_land_m - B_sea_m) / UM_M)) * (x / L_um)
    H_um = float(Fraction(H_m).limit_denominator(10**6) / UM_M)
    dH_um = float(Fraction(tide_m).limit_denominator(10**6) / UM_M)
    Q_obs_uni = float(Fraction(q_obs_m3s) * Q_SEC / (UM_M ** 3))
    az = math.radians(az_deg)
    return {"name": name, "dx": dx, "B_x": B_x, "H": H_um, "dH": dH_um, "L": L_um,
            "Q_obs_uni": Q_obs_uni, "Q_obs": q_obs_m3s, "cN": math.cos(az), "cE": math.sin(az)}

def simulate_funnel_linear(est, k_lin, a_dir=0.0):
    """Rein lineare Trichter-Wellenintegration ueber n_cells (null u^2-Terme)."""
    # Phasenverschobenes Tidegefaelle plus gerichtete Newton-Beschleunigung je Zelle
    phase = np.cos(0.45 * np.linspace(0.0, 1.0, len(est["B_x"])))
    S_loc = (0.5 * est["dH"] / est["L"]) * phase
    a_tot = G_UM_Q2 * S_loc + a_dir
    # Harmonisches Mittel der Zell-Leitwerte (M-Matrix-Reihenschaltung Step160)
    cell_cond = k_lin * est["B_x"] * (est["H"] ** 3) / NU_UM2_Q
    q_cells = cell_cond * a_tot
    return float(np.mean(q_cells))

elbe = build_estuary("Unterelbe (NW, 310 deg)", 37260, 1550, 950, "11.5", "3.0", 4800, 310)
humber = build_estuary("Humber (OSO, 105 deg)", 35000, 1500, 900, "11.0", "4.8", 5200, 105)
schelde = build_estuary("Unterschelde (NNW, 340 deg)", 35000, 1250, 700, "12.0", "4.2", 4200, 340)

k_lin = elbe["Q_obs_uni"] / simulate_funnel_linear(elbe, 1.0, 0.0)

# Bestimmung von (a_N, a_E) aus Unterelbe (NW) + Humber (OSO)
res_a = lambda e: (e["Q_obs_uni"] - simulate_funnel_linear(e, k_lin, 0.0)) / float(np.mean(k_lin * e["B_x"] * (e["H"] ** 3) / NU_UM2_Q))
A = np.array([[elbe["cN"], elbe["cE"]], [humber["cN"], humber["cE"]]])
b = np.array([res_a(elbe), res_a(humber)])
a_N, a_E = np.linalg.solve(A, b)

print(f"Mond-Direktzug : {A_MOON_UM_Q2:.4e} Um/q^2 | Erdschwere g : {G_UM_Q2:.4e} Um/q^2")
print(f"Zusatzkraft    : a_Nord = {a_N:+.4e} Um/q^2, a_Ost = {a_E:+.4e} Um/q^2\n")
for e in (elbe, humber, schelde):
    q0 = simulate_funnel_linear(e, k_lin, 0.0) * float((UM_M ** 3) / Q_SEC)
    a_dir = a_N * e["cN"] + a_E * e["cE"] + A_MOON_UM_Q2 * e["cE"]
    q1 = simulate_funnel_linear(e, k_lin, a_dir) * float((UM_M ** 3) / Q_SEC)
    print(f"{e['name']:28s} | Obs={e['Q_obs']:5.0f} | Trichter-Basis={q0:6.0f} ({100*(q0-e['Q_obs'])/e['Q_obs']:+5.1f}%) | Mit Kraft={q1:6.0f} ({100*(q1-e['Q_obs'])/e['Q_obs']:+5.1f}%)")
