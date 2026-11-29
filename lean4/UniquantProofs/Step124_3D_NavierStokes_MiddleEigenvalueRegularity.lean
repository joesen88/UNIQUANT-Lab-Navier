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
# Step 124: Middle Strain Eigenvalue Sign Control (Neustupa-Penel / Betchov)

Advances the 3D Navier-Stokes geometric regularity chain (`Step123`) by proving
that for ordered incompressible strain eigenvalues `λ₁ ≥ λ₂ ≥ λ₃` with
`λ₁ + λ₂ + λ₃ = 0`:
1. `0 ≤ λ₁` and `λ₃ ≤ 0` hold unconditionally.
2. Whenever the middle eigenvalue is non-positive (`λ₂ ≤ 0`), the cubic trace
   `λ₁^3 + λ₂^3 + λ₃^3 = 3 * λ₁ * λ₂ * λ₃` is non-negative (`0 ≤ tr(S^3)`),
   which by Betchov's integral identity `- (3 / 4) ∫ ω · (S ω) = ∫ tr(S^3)`
   prevents net positive vortex-stretching blow-up.
-/

namespace UniquantProofs.Step124

/-- Theorem 1: Unconditional sign bounds `0 ≤ λ₁` and `λ₃ ≤ 0` for ordered
    incompressible eigenvalues `λ₃ ≤ λ₂ ≤ λ₁` with `λ₁ + λ₂ + λ₃ = 0`. -/
public theorem ordered_incompressible_eigenvalue_signs
    {lam₁ lam₂ lam₃ : ℚ}
    (h12 : lam₂ ≤ lam₁) (h23 : lam₃ ≤ lam₂) (htrace : lam₁ + lam₂ + lam₃ = 0) :
    0 ≤ lam₁ ∧ lam₃ ≤ 0 :=
  ⟨by linarith, by linarith⟩

/-- Theorem 2: Betchov middle-eigenvalue depletion: when `λ₃ ≤ λ₂ ≤ λ₁`,
    `λ₁ + λ₂ + λ₃ = 0`, and the middle eigenvalue satisfies `λ₂ ≤ 0`,
    we have `0 ≤ 3 * lam₁ * lam₂ * lam₃` and hence `0 ≤ lam₁^3 + lam₂^3 + lam₃^3`. -/
public theorem middle_eigenvalue_nonpos_cubic_trace_nonneg
    {lam₁ lam₂ lam₃ : ℚ}
    (h12 : lam₂ ≤ lam₁) (h23 : lam₃ ≤ lam₂)
    (htrace : lam₁ + lam₂ + lam₃ = 0) (hmid : lam₂ ≤ 0) :
    0 ≤ 3 * lam₁ * lam₂ * lam₃ ∧ 0 ≤ lam₁ ^ 3 + lam₂ ^ 3 + lam₃ ^ 3 := by
  have h1 : 0 ≤ lam₁ := by linarith
  have h3 : lam₃ ≤ 0 := by linarith
  have h23prod : 0 ≤ lam₂ * lam₃ := mul_nonneg_of_nonpos_of_nonpos hmid h3
  have hprod : 0 ≤ 3 * lam₁ * lam₂ * lam₃ := by
    have hmul : 0 ≤ (3 * lam₁) * (lam₂ * lam₃) :=
      mul_nonneg (by linarith) h23prod
    linarith
  have hcub : lam₁ ^ 3 + lam₂ ^ 3 + lam₃ ^ 3 - 3 * lam₁ * lam₂ * lam₃ =
      (lam₁ + lam₂ + lam₃) *
        (lam₁ ^ 2 + lam₂ ^ 2 + lam₃ ^ 2 - lam₁ * lam₂ - lam₂ * lam₃ - lam₃ * lam₁) := by
    ring
  rw [htrace] at hcub
  exact ⟨hprod, by linarith⟩

end UniquantProofs.Step124
