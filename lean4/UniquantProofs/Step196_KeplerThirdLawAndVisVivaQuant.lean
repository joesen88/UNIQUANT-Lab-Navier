/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step195_CarnotExergyEfficiencyBound
public import Mathlib.Tactic.Ring

namespace UniquantProofs.Step196

public theorem kepler_third_law_exact (T1 T2 a1 a2 k : Int)
    (h1 : (T1 ^ 2) * k = a1 ^ 3) (h2 : (T2 ^ 2) * k = a2 ^ 3) :
    (T1 ^ 2) * (a2 ^ 3) = (T2 ^ 2) * (a1 ^ 3) := by
  calc (T1 ^ 2) * (a2 ^ 3)
      = (T1 ^ 2) * ((T2 ^ 2) * k) := by rw [← h2]
    _ = (T2 ^ 2) * ((T1 ^ 2) * k) := by ring
    _ = (T2 ^ 2) * (a1 ^ 3) := by rw [h1]

public theorem kepler_vis_viva_circular_exact (a v mu : Int)
    (hcirc : a * (v ^ 2) = mu) :
    a * (v ^ 2) - 2 * mu = -mu := by
  rw [hcirc]
  ring

end UniquantProofs.Step196
