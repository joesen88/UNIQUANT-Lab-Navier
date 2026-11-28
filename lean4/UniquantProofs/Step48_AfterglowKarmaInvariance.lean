/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Step 48: Afterglow-Advantage Potential Invariance and Asymmetric Gain Shift

Formalizes the Reinforcement Learning policy-invariance theorem from
*Konzept: Afterglow-Advantage mit adaptivem Stützrad*: potential-based
afterglow shaping `F_t = γ * Φ(t + 1) - Φ(t)` telescopes over any finite
horizon `T` to `γ^T * Φ(T) - Φ(0)`, leaving optimal policies invariant even
when memory decay is asymmetric (`L⁺ > L⁻`), whereas asymmetric gain
amplification (`H⁺ ≠ H⁻`) shifts the expected value of zero-mean lotteries.
-/

namespace UniquantProofs.Step48

open Finset

/-- Potential-based afterglow shaping term `F_t = γ * Φ(t + 1) - Φ(t)`. -/
public def potentialShaping (γ : ℚ) (Φ : ℕ → ℚ) (t : ℕ) : ℚ :=
  γ * Φ (t + 1) - Φ t

/-- Theorem 1: Discounted sum of potential-based afterglow shaping telescopes
    exactly to `γ^T * Φ(T) - Φ(0)`, independent of intermediate actions. -/
public theorem discounted_potential_telescopes (γ : ℚ) (Φ : ℕ → ℚ) (T : ℕ) :
    ∑ t ∈ range T, γ ^ t * potentialShaping γ Φ t = γ ^ T * Φ T - Φ 0 := by
  induction T with
  | zero =>
    simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    unfold potentialShaping
    ring

/-- Asymmetric gain response on positive vs. negative surprises `δ`. -/
public def asymmetricGainValue (H_pos H_neg δ : ℚ) : ℚ :=
  ((H_pos * δ) + (H_neg * (-δ))) / 2

/-- Theorem 2: Equal gains (`H⁺ = H⁻`) preserve zero expectation on symmetric
    surprises `( +δ, -δ )`, whereas `H⁺ ≠ H⁻` induces a nonzero bias `(H⁺ - H⁻) * δ / 2`. -/
public theorem asymmetric_gain_lottery_bias (H_pos H_neg δ : ℚ) :
    asymmetricGainValue H_pos H_neg δ = (H_pos - H_neg) * δ / 2 := by
  unfold asymmetricGainValue
  ring

/-- Theorem 3: Concrete counterexample showing that `H⁺ > H⁻` and `δ > 0`
    strictly distorts a fair zero-mean lottery into a positive expected return. -/
public theorem asymmetric_gain_distorts_optimum {H_pos H_neg δ : ℚ}
    (hH : H_neg < H_pos) (hδ : 0 < δ) :
    0 < asymmetricGainValue H_pos H_neg δ := by
  rw [asymmetric_gain_lottery_bias]
  have hdiff : 0 < H_pos - H_neg := sub_pos.mpr hH
  have hmul : 0 < (H_pos - H_neg) * δ := mul_pos hdiff hδ
  exact div_pos hmul (by norm_num)

end UniquantProofs.Step48
