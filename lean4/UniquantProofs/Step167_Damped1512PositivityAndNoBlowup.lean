/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step166_LinearBrakingAndDarcyLimit
public import Mathlib.Tactic.Linarith

namespace UniquantProofs.Step167

@[expose] public def dampedFlip1D (b_num b_den f_self f_opp m : ℤ) : ℤ :=
  b_den * (108 * (f_opp - f_self) + 756 * (f_self + f_opp)) + b_num * 756 * m

public theorem damped1D_positivity_and_no_blowup
    {b_num b_den f_pos f_neg : ℤ}
    (hb0 : 0 ≤ b_num) (hb1 : b_num ≤ b_den)
    (hp : 0 ≤ f_pos) (hn : 0 ≤ f_neg) :
    let m := f_pos - f_neg
    let z_pos := dampedFlip1D b_num b_den f_pos f_neg m
    let z_neg := dampedFlip1D b_num b_den f_neg f_pos (-m)
    0 ≤ z_pos ∧ 0 ≤ z_neg ∧ z_pos + z_neg = 1512 * b_den * (f_pos + f_neg) := by
  dsimp only [dampedFlip1D]
  have hc1 : 0 ≤ 648 * b_den + 756 * b_num := by linarith
  have hc2 : 0 ≤ 864 * b_den - 756 * b_num := by linarith
  have h1 : b_den * (108 * (f_neg - f_pos) + 756 * (f_pos + f_neg)) + b_num * 756 * (f_pos - f_neg) =
      (648 * b_den + 756 * b_num) * f_pos + (864 * b_den - 756 * b_num) * f_neg := by ring
  have h2 : b_den * (108 * (f_pos - f_neg) + 756 * (f_neg + f_pos)) + b_num * 756 * -(f_pos - f_neg) =
      (864 * b_den - 756 * b_num) * f_pos + (648 * b_den + 756 * b_num) * f_neg := by ring
  rw [h1, h2]
  exact ⟨by nlinarith, by nlinarith, by ring⟩

end UniquantProofs.Step167
