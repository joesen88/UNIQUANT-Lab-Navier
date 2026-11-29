/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step193_GeostrophicBalanceAndEkmanTransport
public import Mathlib.Tactic.Ring

namespace UniquantProofs.Step194

public theorem greens_law_tsunami_shoaling (A_deep A_shelf h_deep h_shelf k : Int)
    (hh : h_deep = (k ^ 4) * h_shelf)
    (hA : A_shelf = k * A_deep) :
    (A_shelf ^ 4) * h_shelf = (A_deep ^ 4) * h_deep := by
  rw [hh, hA]
  ring

public theorem shallow_water_phase_speed_ratio (c1 c2 g h1 h2 : Int)
    (hc1 : c1 ^ 2 = g * h1) (hc2 : c2 ^ 2 = g * h2) :
    (c1 ^ 2) * h2 = (c2 ^ 2) * h1 := by
  rw [hc1, hc2]
  ring

end UniquantProofs.Step194
