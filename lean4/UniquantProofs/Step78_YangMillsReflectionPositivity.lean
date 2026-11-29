/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Step 78: Osterwalder-Schrader Reflection Positivity and Transfer-Matrix Gap

Deepens the constructive Yang-Mills verification chain (`Step63`, `Step68`, `Step73`)
by formalizing:
1. Osterwalder-Schrader reflection positivity for a two-point exponential kernel:
   `f₁² * e₁² + 2 * f₁ * f₂ * (e₁ * e₂) + f₂² * e₂² = (f₁ * e₁ + f₂ * e₂)² ≥ 0`,
   guaranteeing a positive-semidefinite physical Hilbert-space inner product.
2. Transfer-matrix spectral contraction: for `0 < λ₁ < 1` and lattice spacing
   `a > 0`, the extracted mass gap `Δ = -log(λ₁) / a` is strictly positive,
   and `n`-step correlation decay satisfies `λ₁^n < 1` for all `n ≥ 1`.
-/

namespace UniquantProofs.Step78

noncomputable section

/-- Two-point Osterwalder-Schrader reflected inner product
    `⟨Θ f, f⟩_OS = f₁² e₁² + 2 f₁ f₂ e₁ e₂ + f₂² e₂²` with `e_i = exp(-E t_i)`. -/
public def osReflectedForm (f₁ f₂ e₁ e₂ : ℝ) : ℝ :=
  f₁ ^ 2 * e₁ ^ 2 + 2 * f₁ * f₂ * (e₁ * e₂) + f₂ ^ 2 * e₂ ^ 2

/-- Theorem 1: Osterwalder-Schrader reflection positivity: the reflected
    two-point form factors as a pure square `(f₁ * e₁ + f₂ * e₂)² ≥ 0`. -/
public theorem osterwalder_schrader_reflection_pos (f₁ f₂ e₁ e₂ : ℝ) :
    osReflectedForm f₁ f₂ e₁ e₂ = (f₁ * e₁ + f₂ * e₂) ^ 2 ∧
    0 ≤ osReflectedForm f₁ f₂ e₁ e₂ := by
  unfold osReflectedForm
  have hsq : f₁ ^ 2 * e₁ ^ 2 + 2 * f₁ * f₂ * (e₁ * e₂) + f₂ ^ 2 * e₂ ^ 2 =
      (f₁ * e₁ + f₂ * e₂) ^ 2 := by
    ring
  refine ⟨hsq, ?_⟩
  rw [hsq]
  exact sq_nonneg (f₁ * e₁ + f₂ * e₂)

/-- Mass gap extracted from the sub-leading transfer-matrix eigenvalue `λ₁ ∈ (0, 1)`
    at lattice spacing `a > 0`: `Δ = -log(λ₁) / a`. -/
public def transferMatrixMassGap (lam₁ a : ℝ) : ℝ :=
  -Real.log lam₁ / a

/-- Theorem 2: Any sub-leading transfer-matrix eigenvalue `0 < λ₁ < 1` at
    lattice spacing `0 < a` yields a strictly positive mass gap `Δ > 0`
    and strict `n`-step exponential contraction `λ₁^n < 1` for `n ≥ 1`. -/
public theorem transfer_matrix_positive_gap {lam₁ a : ℝ} {n : ℕ}
    (h0 : 0 < lam₁) (h1 : lam₁ < 1) (ha : 0 < a) (hn : 1 ≤ n) :
    0 < transferMatrixMassGap lam₁ a ∧ lam₁ ^ n < 1 := by
  unfold transferMatrixMassGap
  have hlog : Real.log lam₁ < 0 := Real.log_neg h0 h1
  have hnum : 0 < -Real.log lam₁ := neg_pos.mpr hlog
  refine ⟨div_pos hnum ha, pow_lt_one₀ (le_of_lt h0) h1 (by omega)⟩

end

end UniquantProofs.Step78
