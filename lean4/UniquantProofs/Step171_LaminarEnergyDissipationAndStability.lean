/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step170_GrandUnifiedLinearLaminarSynthesis
public import Mathlib.Tactic.Linarith

namespace UniquantProofs.Step171

open UniquantProofs.Step167

public theorem laminar_shear_contraction_1512 (f_pos f_neg : ℤ) :
    let m := f_pos - f_neg
    let z_pos := dampedFlip1D 1 1 f_pos f_neg m
    let z_neg := dampedFlip1D 1 1 f_neg f_pos (-m)
    z_pos - z_neg = 1296 * m ∧ (z_pos - z_neg) ^ 2 ≤ (1512 * m) ^ 2 := by
  dsimp only [dampedFlip1D]
  have hdiff :
      (1 * (108 * (f_neg - f_pos) + 756 * (f_pos + f_neg)) + 1 * 756 * (f_pos - f_neg)) -
      (1 * (108 * (f_pos - f_neg) + 756 * (f_neg + f_pos)) + 1 * 756 * -(f_pos - f_neg)) =
      1296 * (f_pos - f_neg) := by ring
  refine ⟨hdiff, ?_⟩
  rw [hdiff]
  nlinarith [sq_nonneg (f_pos - f_neg)]

end UniquantProofs.Step171
