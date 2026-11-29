/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step196_KeplerThirdLawAndVisVivaQuant
public import Mathlib.Tactic.Ring

namespace UniquantProofs.Step197

public theorem bernoulli_venturi_pressure_drop (p1 p2 rho v1 v2 : Int)
    (hbern : 2 * p1 + rho * (v1 ^ 2) = 2 * p2 + rho * (v2 ^ 2)) :
    2 * (p1 - p2) = rho * (v2 ^ 2 - v1 ^ 2) := by
  calc 2 * (p1 - p2)
      = (2 * p1 + rho * (v1 ^ 2)) - 2 * p2 - rho * (v1 ^ 2) := by ring
    _ = (2 * p2 + rho * (v2 ^ 2)) - 2 * p2 - rho * (v1 ^ 2) := by rw [hbern]
    _ = rho * (v2 ^ 2 - v1 ^ 2) := by ring

public theorem torricelli_quadruple_head_double_speed (v1 v2 g h1 h2 : Int)
    (hv1 : v1 ^ 2 = 2 * g * h1)
    (hv2 : v2 ^ 2 = 2 * g * h2)
    (hh : h2 = 4 * h1) :
    v2 ^ 2 = (2 * v1) ^ 2 := by
  rw [hv2, hh]
  calc 2 * g * (4 * h1) = 4 * (2 * g * h1) := by ring
    _ = 4 * (v1 ^ 2) := by rw [← hv1]
    _ = (2 * v1) ^ 2 := by ring

end UniquantProofs.Step197
