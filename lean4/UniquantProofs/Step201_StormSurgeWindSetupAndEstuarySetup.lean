/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step200_BicentennialUniquantGrandTheorem
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

namespace UniquantProofs.Step201

public theorem storm_surge_wind_setup_positive
    {rho g h dH kw tau_w L : Int}
    (h_law : rho * g * h * dH = kw * tau_w * L)
    (hkw : 0 < kw) (htau : 0 < tau_w) (hL : 0 < L) :
    0 < rho * g * h * dH := by
  rw [h_law]
  positivity

public theorem storm_surge_double_fetch_exact
    {c dH1 dH2 kw tau_w L1 L2 : Int}
    (hc : c != 0)
    (h1 : c * dH1 = kw * tau_w * L1)
    (h2 : c * dH2 = kw * tau_w * L2)
    (hL : L2 = 2 * L1) :
    dH2 = 2 * dH1 := by
  rw [hL] at h2
  have hmul : c * (dH2 - 2 * dH1) = 0 := by
    calc c * (dH2 - 2 * dH1)
        = c * dH2 - 2 * (c * dH1) := by ring
      _ = kw * tau_w * (2 * L1) - 2 * (kw * tau_w * L1) := by rw [h2, h1]
      _ = 0 := by ring
  have hsub := (mul_eq_zero.mp hmul).resolve_left (bne_iff_ne.mp hc)
  linarith

end UniquantProofs.Step201
