/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step207_DiscreteWilsonActionAndPositivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

namespace UniquantProofs.Step208

public theorem reflection_positivity_single_mode
    {w psi : Int} (hw : 0 <= w) :
    0 <= w * (psi * psi) := by
  have hsq : 0 <= psi * psi := mul_self_nonneg psi
  nlinarith

public theorem transfer_matrix_two_slice_positivity
    {a b x y : Int} (hplus : 0 <= a + b) (hminus : 0 <= a - b) :
    0 <= a * x ^ 2 + 2 * b * x * y + a * y ^ 2 := by
  have h1 : 0 <= (a + b) * (x + y) ^ 2 := by positivity
  have h2 : 0 <= (a - b) * (x - y) ^ 2 := by positivity
  have hid : 2 * (a * x ^ 2 + 2 * b * x * y + a * y ^ 2) =
      (a + b) * (x + y) ^ 2 + (a - b) * (x - y) ^ 2 := by ring
  linarith

end UniquantProofs.Step208
