/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step220_ComplexitySeparationSynthesis
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

namespace UniquantProofs.Step221

public def onWeierstrass (a b x y : Rat) : Prop :=
  y ^ 2 = x ^ 3 + a * x + b

public theorem elliptic_negation_on_curve {a b x y : Rat}
    (h : onWeierstrass a b x y) :
    onWeierstrass a b x (-y) := by
  unfold onWeierstrass at *
  linear_combination h

public theorem elliptic_nonsingular_discriminant {a b : Rat}
    (hdelta : ¬ (-16 * (4 * a ^ 3 + 27 * b ^ 2) = 0)) :
    ¬ (4 * a ^ 3 + 27 * b ^ 2 = 0) := by
  intro h
  apply hdelta
  rw [h]; ring

end UniquantProofs.Step221
