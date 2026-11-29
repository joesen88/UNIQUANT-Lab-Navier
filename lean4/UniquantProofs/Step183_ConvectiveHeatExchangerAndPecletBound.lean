/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step182_HeatTransferFourierAndMaximumPrinciple
public import Mathlib.Tactic.Linarith

namespace UniquantProofs.Step183

@[expose] public def convHeatFlip1512 (T_self T_opp u : Int) : Int :=
  252 * (T_opp - T_self) + 756 * (T_self + T_opp) + 252 * u * (T_self - T_opp)

public theorem convective_heat_conservation (T_pos T_neg u : Int) :
    convHeatFlip1512 T_pos T_neg u + convHeatFlip1512 T_neg T_pos u =
      1512 * (T_pos + T_neg) := by
  unfold convHeatFlip1512
  ring

public theorem convective_thermal_maximum_principle
    {T_min T_max T_pos T_neg u : Int}
    (hu1 : -2 <= u) (hu2 : u <= 4)
    (h1 : T_min <= T_pos) (h2 : T_pos <= T_max)
    (h3 : T_min <= T_neg) (h4 : T_neg <= T_max) :
    1512 * T_min <= convHeatFlip1512 T_pos T_neg u /\
    convHeatFlip1512 T_pos T_neg u <= 1512 * T_max := by
  unfold convHeatFlip1512
  have hc1 : 0 <= 504 + 252 * u := by linarith
  have hc2 : 0 <= 1008 - 252 * u := by linarith
  have hid : 252 * (T_neg - T_pos) + 756 * (T_pos + T_neg) + 252 * u * (T_pos - T_neg) =
      (504 + 252 * u) * T_pos + (1008 - 252 * u) * T_neg := by ring
  rw [hid]
  exact And.intro (by nlinarith) (by nlinarith)


public theorem unbounded_convective_thermal_conservation (u Tp Tn : Int) : (1512 * Tp - 252 * (Tp - Tn) - 378 * u * (Tp - Tn)) + (1512 * Tn + 252 * (Tp - Tn) + 378 * u * (Tp - Tn)) = 1512 * (Tp + Tn) := by ring

end UniquantProofs.Step183
