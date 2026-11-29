/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step203_EstuarySaltWedgeStratificationAndMixing
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

namespace UniquantProofs.Step204

public theorem chezy_quadruple_slope_double_velocity
    {v1 v2 L C2 R dZ1 dZ2 : Int} (hL : L != 0)
    (h1 : (v1 ^ 2) * L = C2 * R * dZ1) (h2 : (v2 ^ 2) * L = C2 * R * dZ2)
    (hslope : dZ2 = 4 * dZ1) : v2 ^ 2 = (2 * v1) ^ 2 := by
  rw [hslope] at h2
  have hmul : L * (v2 ^ 2 - (2 * v1) ^ 2) = 0 := by
    calc L * (v2 ^ 2 - (2 * v1) ^ 2) = (v2 ^ 2) * L - 4 * ((v1 ^ 2) * L) := by ring
      _ = 0 := by rw [h2, h1]; ring
  linarith [(mul_eq_zero.mp hmul).resolve_left (bne_iff_ne.mp hL)]

public theorem bed_shear_no_erosion_bound {rho g R dZ tau_crit L : Int}
    (hshields : rho * g * R * dZ <= tau_crit * L) : 0 <= tau_crit * L - rho * g * R * dZ := by
  linarith

end UniquantProofs.Step204
