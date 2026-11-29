/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Step 123: Betchov Cubic Identity and Incompressible Strain-Eigenvalue Bound

Advances the 3D Navier-Stokes geometric depletion program (`Step101`–`Step122`)
by formalizing the algebraic consequences of incompressibility `λ₁ + λ₂ + λ₃ = 0`
for the eigenvalues `(λ₁, λ₂, λ₃)` of the symmetric strain-rate tensor `S`:
1. Exact Betchov cubic trace identity: `λ₁ + λ₂ + λ₃ = 0` implies
   `λ₁^3 + λ₂^3 + λ₃^3 = 3 * λ₁ * λ₂ * λ₃` and
   `λ₁^2 + λ₂^2 + λ₃^2 = -2 * (λ₁ * λ₂ + λ₂ * λ₃ + λ₃ * λ₁)`.
2. Sharp two-thirds Frobenius-norm ceiling on the largest eigenvalue:
   `λ₁ + λ₂ + λ₃ = 0` forces `3 * λ₁^2 ≤ 2 * (λ₁^2 + λ₂^2 + λ₃^2)`, reducing
   the worst-case stretching square factor from `1` down to `2 / 3`.
-/

namespace UniquantProofs.Step123

/-- Theorem 1: Betchov cubic and quadratic eigenvalue identities under
    incompressibility `λ₁ + λ₂ + λ₃ = 0`. -/
public theorem betchov_eigenvalue_identities {lam₁ lam₂ lam₃ : ℚ}
    (htrace : lam₁ + lam₂ + lam₃ = 0) :
    lam₁ ^ 3 + lam₂ ^ 3 + lam₃ ^ 3 = 3 * lam₁ * lam₂ * lam₃ ∧
    lam₁ ^ 2 + lam₂ ^ 2 + lam₃ ^ 2 =
      -2 * (lam₁ * lam₂ + lam₂ * lam₃ + lam₃ * lam₁) := by
  have h1 : lam₁ ^ 3 + lam₂ ^ 3 + lam₃ ^ 3 - 3 * lam₁ * lam₂ * lam₃ =
      (lam₁ + lam₂ + lam₃) *
        (lam₁ ^ 2 + lam₂ ^ 2 + lam₃ ^ 2 - lam₁ * lam₂ - lam₂ * lam₃ - lam₃ * lam₁) := by
    ring
  have h2 : (lam₁ + lam₂ + lam₃) ^ 2 =
      lam₁ ^ 2 + lam₂ ^ 2 + lam₃ ^ 2 +
        2 * (lam₁ * lam₂ + lam₂ * lam₃ + lam₃ * lam₁) := by
    ring
  rw [htrace] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- Theorem 2: Incompressible two-thirds strain-eigenvalue ceiling:
    `lam₁ + lam₂ + lam₃ = 0` enforces `3 * lam₁^2 ≤ 2 * (lam₁^2 + lam₂^2 + lam₃^2)`,
    saturated when `lam₂ = lam₃ = -lam₁ / 2`. -/
public theorem incompressible_strain_eigenvalue_two_thirds_bound
    {lam₁ lam₂ lam₃ : ℚ} (htrace : lam₁ + lam₂ + lam₃ = 0) :
    3 * lam₁ ^ 2 ≤ 2 * (lam₁ ^ 2 + lam₂ ^ 2 + lam₃ ^ 2) := by
  have hlam1 : lam₁ = -(lam₂ + lam₃) := by linarith
  have hdiff : 2 * (lam₁ ^ 2 + lam₂ ^ 2 + lam₃ ^ 2) - 3 * lam₁ ^ 2 =
      (lam₂ - lam₃) ^ 2 := by
    rw [hlam1]
    ring
  have hsq : 0 ≤ (lam₂ - lam₃) ^ 2 := sq_nonneg (lam₂ - lam₃)
  linarith

end UniquantProofs.Step123
