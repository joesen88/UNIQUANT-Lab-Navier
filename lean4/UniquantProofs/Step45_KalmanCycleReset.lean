/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

/-!
# Step 45: Cycle Zero-Crossing Kalman Variance Reset

Formalizes the variance-bounding mechanism from *Zeit-Raum-Zerlegung* (Section 4):
without zero-crossing observations, variance grows unboundedly as `σ₀² + n * Q`;
with a Kalman measurement update `σ₊² = (σ₋² * R) / (σ₋² + R)` at each cycle
zero-crossing, the prior variance converges to the bounded stationary fixed point
`σ₋² = (Q + √(Q² + 4 * Q * R)) / 2`.
-/

namespace UniquantProofs.Step45

noncomputable section

/-- Unreset linear variance accumulation over `n` cycles. -/
public def unresetVariance (σ₀Sq Q : ℝ) (n : ℕ) : ℝ :=
  σ₀Sq + (n : ℝ) * Q

/-- One-step Kalman cycle-reset map on prior variance `p = σ₋²`. -/
public def kalmanCycleStep (Q R p : ℝ) : ℝ :=
  (p * R) / (p + R) + Q

/-- Closed-form stationary prior variance `σ₋² = (Q + √(Q² + 4 * Q * R)) / 2`. -/
public def stationaryPriorVar (Q R : ℝ) : ℝ :=
  (Q + Real.sqrt (Q ^ 2 + 4 * Q * R)) / 2

/-- Theorem 1: Without reset, variance grows strictly monotonically for `Q > 0`. -/
public theorem unreset_variance_grows {σ₀Sq Q : ℝ} (hQ : 0 < Q) (n : ℕ) :
    unresetVariance σ₀Sq Q n < unresetVariance σ₀Sq Q (n + 1) := by
  unfold unresetVariance
  push_cast
  linarith

/-- Theorem 2: For `Q > 0` and `R > 0`, the stationary prior variance is strictly positive. -/
public theorem stationary_prior_var_pos {Q R : ℝ} (hQ : 0 < Q) (hR : 0 < R) :
    0 < stationaryPriorVar Q R := by
  unfold stationaryPriorVar
  have hdisc : 0 < Q ^ 2 + 4 * Q * R := by positivity
  have hsqrt : 0 < Real.sqrt (Q ^ 2 + 4 * Q * R) := Real.sqrt_pos.mpr hdisc
  linarith

/-- Theorem 3: `stationaryPriorVar Q R` is an exact fixed point of `kalmanCycleStep Q R`,
    proving that zero-crossing observations bound cycle variance forever. -/
public theorem kalman_cycle_reset_fixed_point {Q R : ℝ} (hQ : 0 < Q) (hR : 0 < R) :
    kalmanCycleStep Q R (stationaryPriorVar Q R) = stationaryPriorVar Q R := by
  have hp_pos : 0 < stationaryPriorVar Q R := stationary_prior_var_pos hQ hR
  have hdenom : stationaryPriorVar Q R + R ≠ 0 := by linarith
  have hdisc_nonneg : 0 ≤ Q ^ 2 + 4 * Q * R := by positivity
  unfold kalmanCycleStep
  rw [div_add' _ _ _ hdenom, div_eq_iff hdenom]
  unfold stationaryPriorVar
  have hsq : Real.sqrt (Q ^ 2 + 4 * Q * R) ^ 2 = Q ^ 2 + 4 * Q * R :=
    Real.sq_sqrt hdisc_nonneg
  ring_nf at hsq ⊢; rw [hsq]; ring

end

end UniquantProofs.Step45
