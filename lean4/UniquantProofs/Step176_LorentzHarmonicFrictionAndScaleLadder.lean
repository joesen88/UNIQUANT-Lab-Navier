/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step175_OceanVirialEquipartitionAndZeroDrift
public import Mathlib.Tactic.Linarith

namespace UniquantProofs.Step176

public theorem lorentz_harmonic_friction_positive
    {pi_num pi_den h r cf U_hat : Int}
    (h_law : 3 * pi_num * h * r = 8 * cf * U_hat * pi_den)
    (hcf : 0 < cf) (hU : 0 < U_hat) (hpi : 0 < pi_den) :
    0 < 3 * pi_num * h * r := by
  rw [h_law]
  positivity

public theorem uni_scale_ladder_no_upward_feedback (coarse rem k : Int)
    (h0 : 0 <= rem) (hk : rem < k) :
    (k * coarse + rem) / k = coarse := by
  have hkpos : 0 < k := by linarith
  rw [Int.mul_add_ediv_left coarse rem (ne_of_gt hkpos), Int.ediv_eq_zero_of_lt h0 hk, add_zero]

end UniquantProofs.Step176
