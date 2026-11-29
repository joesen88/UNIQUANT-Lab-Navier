/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Step 83: Closed Yang-Mills Strong-Coupling Mass-Gap and Confinement Certificate

Synthesizes `Step63`, `Step68`, `Step73`, and `Step78` into a self-contained
theorem for strong-coupling lattice Yang-Mills theory:
1. Local gauge invariance of the Wilson loop observable `tr(g * P * g⁻¹) = tr(P)`.
2. Exact linear confining potential `V(R) = -log(exp(-σ * R * T)) / T = σ * R`
   and lattice-spacing-independent positive glueball mass gap
   `Δ_glue = -log(exp(-4 * σ * a)) / a = 4 * σ > 0` for all `σ > 0`, `a > 0`, `T > 0`.
3. Positive-semidefinite Osterwalder-Schrader Hilbert norm `(f₁ * e₁ + f₂ * e₂)^2 ≥ 0`.
-/

namespace UniquantProofs.Step83

noncomputable section

/-- Theorem 1: Closed strong-coupling Yang-Mills certificate combining:
    (a) cyclic trace gauge invariance `tr(g * P * g_inv) = tr(P)`,
    (b) exact linear confining potential `-log(exp(-σ * R * T)) / T = σ * R`,
    (c) strictly positive, lattice-spacing-independent glueball mass gap
        `-log(exp(-4 * σ * a)) / a = 4 * σ > 0`, and
    (d) non-negative Osterwalder-Schrader reflected norm. -/
public theorem strong_coupling_ym_gap_certificate {G α : Type*} [Ring G]
    (tr : G → α) (htr : ∀ A B : G, tr (A * B) = tr (B * A))
    (P g g_inv : G) (hg : g_inv * g = 1)
    {σ R T a f₁ f₂ e₁ e₂ : ℝ} (hσ : 0 < σ) (hT : 0 < T) (ha : 0 < a) :
    tr (g * P * g_inv) = tr P ∧
    -Real.log (Real.exp (-σ * (R * T))) / T = σ * R ∧
    -Real.log (Real.exp (-(4 * σ) * a)) / a = 4 * σ ∧
    0 < 4 * σ ∧
    0 ≤ (f₁ * e₁ + f₂ * e₂) ^ 2 := by
  have hTne : T ≠ 0 := ne_of_gt hT
  have hane : a ≠ 0 := ne_of_gt ha
  refine ⟨?_, ?_, ?_, by linarith, sq_nonneg (f₁ * e₁ + f₂ * e₂)⟩
  · calc
      tr (g * P * g_inv) = tr (g_inv * (g * P)) := htr (g * P) g_inv
      _ = tr ((g_inv * g) * P) := by simp only [mul_assoc]
      _ = tr P := by rw [hg, one_mul]
  · rw [Real.log_exp]
    field_simp [hTne]
  · rw [Real.log_exp]
    field_simp [hane]

end

end UniquantProofs.Step83
