/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step206_NonAbelianGaugeLoopTraceInvariance
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

namespace UniquantProofs.Step207

public def wilsonPlaquetteAction (beta trId trP : Int) : Int :=
  beta * (trId - trP)

public theorem wilson_action_nonnegative {beta trId trP : Int}
    (hbeta : 0 < beta) (hbound : trP <= trId) :
    0 <= wilsonPlaquetteAction beta trId trP := by
  unfold wilsonPlaquetteAction
  nlinarith

public theorem wilson_action_zero_at_vacuum (beta trId : Int) :
    wilsonPlaquetteAction beta trId trId = 0 := by
  unfold wilsonPlaquetteAction; ring

public theorem wilson_quadratic_field_strength_nonneg
    {beta fxy fxz fyz : Int} (hbeta : 0 < beta) :
    0 <= beta * (fxy ^ 2 + fxz ^ 2 + fyz ^ 2) := by
  have hsq : 0 <= fxy ^ 2 + fxz ^ 2 + fyz ^ 2 := by positivity
  nlinarith

end UniquantProofs.Step207
