/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step194_ShallowWaterGreensLawShoaling
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

namespace UniquantProofs.Step195

public theorem clausius_entropy_production_nonneg
    {Q_hot Q_cold T_hot T_cold : Int}
    (hclausius : Q_hot * T_cold <= Q_cold * T_hot) :
    0 <= Q_cold * T_hot - Q_hot * T_cold := by
  linarith

public theorem carnot_work_efficiency_bound
    {Q_hot Q_cold W T_hot T_cold : Int}
    (henergy : Q_hot = W + Q_cold)
    (hclausius : Q_hot * T_cold <= Q_cold * T_hot) :
    W * T_hot <= Q_hot * (T_hot - T_cold) := by
  rw [henergy] at hclausius ⊢
  have hid : (W + Q_cold) * (T_hot - T_cold) - W * T_hot =
      Q_cold * T_hot - (W + Q_cold) * T_cold := by ring
  linarith

end UniquantProofs.Step195
