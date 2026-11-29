/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Step 149: Force-Induced Particle Location Transition Probabilities

Connects the user's timeless linear momentum field (`Step146`–`Step148`) to
probabilistic particle location transitions without any time variable:
1. Normalized transition probability `forceTransitionProb w i j = w i j / ∑ k, w i k`
   derived from non-negative directional force weights `w i j ≥ 0` with
   positive total local weight `0 < ∑ k, w i k`.
2. Exact Kolmogorov probability axioms: `0 ≤ forceTransitionProb w i j`,
   `forceTransitionProb w i j ≤ 1`, and `∑ j, forceTransitionProb w i j = 1`
   for every location `i : ι`.
3. Zero-force rest theorem: when no off-diagonal directional force acts
   (`∀ j ≠ i, w i j = 0`) and `0 < w i i`, the particle stays at location `i`
   with probability `1` (`forceTransitionProb w i i = 1`).
-/

namespace UniquantProofs.Step149

open Finset

/-- Normalized spatial transition probability `P(i → j) = w i j / ∑ k, w i k`
    induced by non-negative directional force weights `w : ι → ι → ℝ`. -/
@[expose] public noncomputable def forceTransitionProb {ι : Type*} [Fintype ι]
    (w : ι → ι → ℝ) (i j : ι) : ℝ :=
  w i j / ∑ k : ι, w i k

/-- Theorem 1 (Kolmogorov Probability Axioms): For any non-negative directional
    force weights `0 ≤ w i j` with positive local partition sum `0 < ∑ k, w i k`,
    the induced transition probabilities satisfy `0 ≤ P(i → j) ≤ 1` and
    `∑ j, P(i → j) = 1`. -/
public theorem force_transition_prob_axioms {ι : Type*} [Fintype ι]
    (w : ι → ι → ℝ) (i : ι)
    (hnonneg : ∀ j : ι, 0 ≤ w i j)
    (hpos : 0 < ∑ k : ι, w i k) :
    (∀ j : ι, 0 ≤ forceTransitionProb w i j ∧ forceTransitionProb w i j ≤ 1) ∧
    ∑ j : ι, forceTransitionProb w i j = 1 := by
  unfold forceTransitionProb
  have hne : ∑ k : ι, w i k ≠ 0 := ne_of_gt hpos
  constructor
  · intro j
    refine ⟨div_nonneg (hnonneg j) (le_of_lt hpos), ?_⟩
    rw [div_le_one hpos]
    exact Finset.single_le_sum (fun k _ => hnonneg k) (mem_univ j)
  · simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul, mul_inv_cancel₀ hne]

/-- Theorem 2 (Zero-Force Rest Localization): If no off-diagonal directional
    force acts from `i` (`∀ j, j ≠ i → w i j = 0`) and `0 < w i i`, the particle
    remains at `i` with certainty (`forceTransitionProb w i i = 1`). -/
public theorem zero_force_particle_rest {ι : Type*} [Fintype ι]
    (w : ι → ι → ℝ) (i : ι)
    (hrest : ∀ j : ι, j ≠ i → w i j = 0)
    (hself : 0 < w i i) :
    forceTransitionProb w i i = 1 := by
  unfold forceTransitionProb
  have hsum : ∑ k : ι, w i k = w i i :=
    Finset.sum_eq_single i (fun k _ hk => hrest k hk) (fun h => absurd (mem_univ i) h)
  rw [hsum, div_self (ne_of_gt hself)]

end UniquantProofs.Step149
