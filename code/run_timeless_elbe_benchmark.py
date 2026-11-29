import json
from pathlib import Path
import numpy as np

DATA = Path("data/quant_native_hydro")
LQ_MM = (11242217175.0 / 506.0) * 1000.0
geom = dict(np.load(DATA / "geometry.npz", allow_pickle=False))
params = json.loads((DATA / "parameters.json").read_text())["values"]
manifest = json.loads((DATA / "manifest.json").read_text())
theta = np.asarray(manifest["frozen_v3_theta"], dtype=float)
dx, zbed, x, centers = geom["dx_xi"], geom["zbed_xi"], geom["s_edge_xi"], geom["s_center_xi"]
L = float(x[-1] - x[0])
fric = geom["friction_weight_inverse_xi"] * (1.0 + theta[0] + theta[1] * (2.0 * (x - x[0]) / L - 1.0))
b = geom["bottom_width_xi"] * (1.0 + theta[2] + theta[3] * (2.0 * (centers - x[0]) / L - 1.0))
dt = params["sample_interval_q"] / 32.0
w_base = dt * dt * params["gravity"] / ((1.0 + dt * params["wall_coefficient"] * fric) * geom["face_control_length_xi"])
for cid, meta in manifest["cases"].items():
    case = dict(np.load(DATA / meta["file"], allow_pickle=False))
    mask = np.asarray(case["analysis_mask"], dtype=bool)
    obs, bnd, st_pos = case["observed_xi"][mask][:, [1, 2, 4, 5]], case["boundary_xi"][mask], case["station_s_xi"][[1, 2, 4, 5]]
    sq_err = []
    for t in range(len(obs)):
        sea_h, land_h = float(bnd[t, 0]), float(bnd[t, 1])
        eta_ref = sea_h + (land_h - sea_h) * (centers - x[0]) / L
        C = dx * (b + 2.0 * geom["side_slope"] * np.maximum(eta_ref - zbed, 1e-12))
        hf = np.maximum(0.5 * (sea_h + land_h) - geom["edge_zbed_xi"], 1e-12)
        wf = w_base * hf * (geom["edge_bottom_width_xi"] + geom["edge_side_slope"] * hf)
        diag = C + wf[:-1] + wf[1:]
        alpha, w_tot = C / diag, wf[:-1] + wf[1:]
        p_l, p_r = np.where(w_tot > 0, wf[:-1] / w_tot, 0.0), np.where(w_tot > 0, wf[1:] / w_tot, 0.0)
        rhs = C * eta_ref
        rhs[0] += wf[0] * sea_h
        rhs[-1] += wf[-1] * land_h
        eta = term = rhs / diag
        for _ in range(300):
            term = (1.0 - alpha) * (p_l * np.r_[0.0, term[:-1]] + p_r * np.r_[term[1:], 0.0])
            eta = eta + term
        sq_err.append((np.interp(st_pos, centers, eta) - obs[t]) ** 2)
    rmse = float(np.sqrt(np.mean(sq_err)))
    print(f"{cid:10s} ({meta['role']:5s}): RMSE = {rmse:.4e} Lq ({rmse * LQ_MM:6.1f} mm)")
