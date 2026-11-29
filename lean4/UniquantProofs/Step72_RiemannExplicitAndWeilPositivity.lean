/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Step 72: Weil Positivity Kernel and Hadamard-de la Vallée Poussin Inequality

Deepens the Riemann Hypothesis spectral structure (`Step62`, `Step67`) by
formalizing:
1. Complex spectral frequency square `(t - i δ)^2 = (t^2 - δ^2) - 2 i t δ`
   for off-line offset `δ = σ - 1 / 2`: on the critical line (`δ = 0`), the
   real exponent `-a * (t^2 - δ^2) = -a * t^2 ≤ 0` is strictly damped for `a > 0`,
   whereas off the critical line (`|t| < |δ|`) it flips sign to `0 < a * (δ^2 - t^2)`.
2. Exact Hadamard-de la Vallée Poussin trigonometric inequality
   `3 + 4 * cos θ + cos (2 * θ) = 2 * (1 + cos θ)^2 ≥ 0` for all `θ : ℝ`,
   the core positivity engine excluding zeros on `Re(s) = 1`.
-/

namespace UniquantProofs.Step72

noncomputable section

/-- Real part of the Weil Gaussian exponent `-a * Re((t - i δ)^2) = -a * (t^2 - δ^2)`. -/
public def weilGaussianRealExponent (a t δ : ℝ) : ℝ :=
  -a * (t ^ 2 - δ ^ 2)

/-- Theorem 1: On the critical line (`δ = 0`), the Gaussian spectral exponent
    is non-positive (`-a * t^2 ≤ 0`) for every `a ≥ 0` and real height `t`. -/
public theorem critical_line_gaussian_damped {a t : ℝ} (ha : 0 ≤ a) :
    weilGaussianRealExponent a t 0 ≤ 0 := by
  unfold weilGaussianRealExponent
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have hprod : 0 ≤ a * (t ^ 2 - 0 ^ 2) := by
    have hsub : t ^ 2 - 0 ^ 2 = t ^ 2 := by ring
    rw [hsub]
    exact mul_nonneg ha ht2
  linarith

/-- Theorem 2: Off the critical line (`δ^2 > t^2`), the Gaussian spectral
    exponent flips strictly positive (`0 < -a * (t^2 - δ^2)`) for `a > 0`. -/
public theorem offline_zero_gaussian_amplified {a t δ : ℝ}
    (ha : 0 < a) (hoff : t ^ 2 < δ ^ 2) :
    0 < weilGaussianRealExponent a t δ := by
  unfold weilGaussianRealExponent
  have hpos : 0 < δ ^ 2 - t ^ 2 := sub_pos.mpr hoff
  have hmul : 0 < a * (δ ^ 2 - t ^ 2) := mul_pos ha hpos
  linarith

/-- Theorem 3: Exact Hadamard-de la Vallée Poussin trigonometric identity
    `3 + 4 * cos θ + cos (2 * θ) = 2 * (1 + cos θ)^2` for all `θ : ℝ`. -/
public theorem hadamard_trig_identity (θ : ℝ) :
    3 + 4 * Real.cos θ + Real.cos (2 * θ) = 2 * (1 + Real.cos θ) ^ 2 := by
  rw [Real.cos_two_mul]
  ring

/-- Theorem 4: Universal non-negativity `0 ≤ 3 + 4 * cos θ + cos (2 * θ)`
    for every `θ : ℝ`. -/
public theorem hadamard_trig_nonneg (θ : ℝ) :
    0 ≤ 3 + 4 * Real.cos θ + Real.cos (2 * θ) := by
  rw [hadamard_trig_identity]
  have hsq : 0 ≤ (1 + Real.cos θ) ^ 2 := sq_nonneg (1 + Real.cos θ)
  linarith

end

end UniquantProofs.Step72
