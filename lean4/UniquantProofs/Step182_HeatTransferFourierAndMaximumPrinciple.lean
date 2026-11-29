/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step181_SubsonicMachPositivityBound
public import Mathlib.Tactic.Linarith

namespace UniquantProofs.Step182

@[expose] public def heatFlip1512 (T_self T_opp : Int) : Int :=
  252 * (T_opp - T_self) + 756 * (T_self + T_opp)

public theorem fourier_heat_flux_contraction (T_pos T_neg : Int) :
    heatFlip1512 T_pos T_neg - heatFlip1512 T_neg T_pos =
      -504 * (T_pos - T_neg) := by
  unfold heatFlip1512
  ring

public theorem thermal_maximum_principle_1512 {T_min T_max T_pos T_neg : Int}
    (h1 : T_min <= T_pos) (h2 : T_pos <= T_max)
    (h3 : T_min <= T_neg) (h4 : T_neg <= T_max) :
    1512 * T_min <= heatFlip1512 T_pos T_neg /\
    heatFlip1512 T_pos T_neg <= 1512 * T_max := by
  unfold heatFlip1512
  exact And.intro (by linarith) (by linarith)

end UniquantProofs.Step182
