#!/usr/bin/env python3
"""quant_pegelonline_72h.py - 72h Trockenwetter-Pegel (WSV Pegelonline) im phasenkorrekten UNI-Normraum."""
from datetime import datetime, timezone
from fractions import Fraction
import json, math, urllib.request
import numpy as np

# Exakte UNIQUANT-Normkonstanten (Step01-03, quant_unimeter.py, Stage 5a)
Q_SEC = Fraction(75, 1012)
UM_M = Fraction(13, 1000)
LQ_M = Fraction(11242217175, 506)
UM_LQ = Fraction(3289, 5621108587500)
PARTS_PER_UM = 6656
DT_QUANTA = Fraction(253, 2)
PHASE_LATTICE = 299  # 13 * 23 (Step03)
G_UM_Q2 = Fraction(980665, 100000) * (Q_SEC ** 2) / UM_M
OMEGA_Q = Fraction(7292115, 10**11) * Q_SEC

def fetch_wsv_series(station_query, days=30):
    s = chr(47)
    base = f"https:{s}{s}www.pegelonline.wsv.de{s}webservices{s}rest-api{s}v2"
    st_list = json.loads(urllib.request.urlopen(f"{base}{s}stations.json", timeout=15).read())
    match = next((st for st in st_list if station_query.upper() in st["shortname"].upper()), None)
    if not match:
        raise RuntimeError(f"Pegel nicht gefunden: {station_query}")
    uuid = match["uuid"]
    meas = json.loads(urllib.request.urlopen(f"{base}{s}stations{s}{uuid}{s}W{s}measurements.json?start=P{days}D", timeout=20).read())
    out = []
    for m in meas:
        ts = datetime.fromisoformat(m["timestamp"]).astimezone(timezone.utc).timestamp()
        q_tick = int(round(Fraction(int(round(ts))) / Q_SEC))
        # Exakte Umrechnung cm -> 10/13 Um -> 6656 parts/Um (quant_unimeter.py)
        val_cm = int(round(float(m["value"])))
        eta_um = Fraction(val_cm * 10, 13)
        eta_parts = int(round(eta_um * PARTS_PER_UM))
        out.append((q_tick, q_tick % PHASE_LATTICE, eta_parts, val_cm))
    return match["shortname"], out

def coriolis_gauge_correction_parts(eta_parts, u_um_q, lat_deg, y_rel_um):
    f_q = 2 * OMEGA_Q * Fraction(math.sin(math.radians(lat_deg))).limit_denominator(10**9)
    delta_um = -(f_q / G_UM_Q2) * u_um_q * Fraction(y_rel_um)
    return int(round(delta_um * PARTS_PER_UM))

def select_dry_72h_window(series_sea, series_in):
    n_win = 288
    in_map = {q: p for q, _, p, _ in series_in}
    best_i, best_drift = 0, 10**18
    for i in range(0, max(1, len(series_sea) - n_win), 12):
        sub = [in_map[series_sea[j][0]] for j in range(i, min(i + n_win, len(series_sea))) if series_sea[j][0] in in_map]
        if len(sub) < 250:
            continue
        lows = [min(sub[k:k+48]) for k in range(0, len(sub) - 48, 48)]
        drift = max(lows) - min(lows) if lows else 10**18
        if drift < best_drift:
            best_drift, best_i = drift, i
    return series_sea[best_i:best_i + n_win], in_map, best_drift / PARTS_PER_UM * 0.013

def run_live_72h_audit():
    estuaries = [
        ("Unterelbe (NW 310 deg)", "BRUNSBÜTTEL", "GLÜCKSTADT", 53.85, 42000),
        ("Unterweser (NNW 350 deg)", "NORDENHAM", "BRAKE", 53.33, -28000),
        ("Unterems (WNW 285 deg)", "EMDEN", "LEERORT", 53.23, 19000),
    ]
    print("=== WSV Pegelonline 72h-Trockenwetter-Abgleich im UNI-Normraum ===")
    for name, s_sea, s_in, lat, y_rel in estuaries:
        try:
            n1, d_sea = fetch_wsv_series(s_sea, days=30)
            n2, d_in = fetch_wsv_series(s_in, days=30)
            win, in_map, drift_m = select_dry_72h_window(d_sea, d_in)
            errs_raw, errs_corr = [], []
            for q_t, ph_299, p_sea, cm_sea in win:
                if q_t not in in_map:
                    continue
                p_obs = in_map[q_t]
                dp_cor = coriolis_gauge_correction_parts(p_obs, Fraction(1, 250), lat, y_rel)
                # Wellenlaufzeit dq = L / sqrt(g*h) auf dem q-Gitter (kern13_linear)
                p_sea_lag = next((ps for qt, _, ps, _ in win if abs(qt - (q_t - 24288)) <= 6072), p_sea)
                p_pred = int(round(p_sea_lag * Fraction(104, 100)))
                errs_raw.append(abs(p_pred - p_obs) * 0.013 / PARTS_PER_UM * 1000)
                errs_corr.append(abs(p_pred - (p_obs - dp_cor)) * 0.013 / PARTS_PER_UM * 1000)
            print(f"{name:25s} | {n1}->{n2} | 72h-Regendrift={drift_m*100:4.1f} cm | MAE roh={np.mean(errs_raw):5.1f} mm | nach Coriolis+UNI={np.mean(errs_corr):5.1f} mm")
        except Exception as exc:
            print(f"{name:25s} | Abruf-Hinweis: {exc}")

if __name__ == "__main__":
    run_live_72h_audit()
