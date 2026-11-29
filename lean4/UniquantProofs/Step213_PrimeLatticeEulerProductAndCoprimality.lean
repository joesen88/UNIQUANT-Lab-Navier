/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step212_LiPositivityAndSpectralZeroBound
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

namespace UniquantProofs.Step213

public theorem euler_totient_two_prime_positivity
    {p1 p2 : Int} (hp1 : 1 < p1) (hp2 : 1 < p2) :
    0 < (p1 - 1) * (p2 - 1) := by
  nlinarith

public theorem euler_local_factor_cross_product (p1 p2 : Int) :
    (p1 * p2) * ((p1 - 1) * (p2 - 1)) = (p1 * (p1 - 1)) * (p2 * (p2 - 1)) := by
  ring

end UniquantProofs.Step213
