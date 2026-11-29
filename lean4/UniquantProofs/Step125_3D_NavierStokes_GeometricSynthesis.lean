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
# Step 125: 3D Navier-Stokes Geometric and Spectral Depletion Synthesis (`Step01`–`Step125`)

Completes the 125-module milestone by unifying the four geometric and cascade
inhibition theorems from `Step121`–`Step124` into one theorem (`0 sorry`):
1. Tao forward shell-cascade finite-horizon bound `t₀ * (1 - r^N) / (1 - r) < t₀ / (1 - r)`.
2. Helicity-conservation wavenumber capacity gap `2 * k₀ * E₀ < 2 * k₁ * E₀`.
3. Incompressible two-thirds strain eigenvalue ceiling `3 * lam₁^2 ≤ 2 * (lam₁^2 + lam₂^2 + lam₃^2)`.
4. Betchov middle-eigenvalue depletion `0 ≤ lam₁^3 + lam₂^3 + lam₃^3` for `lam₂ ≤ 0`.
-/

namespace UniquantProofs.Step125

/-- Synthesis Theorem (`125 / 125` modules): unites Tao cascade horizon,
    helicity wavenumber gap, two-thirds strain bound, and Betchov cubic trace
    positivity into a single kernel-checked theorem (`0 sorry`). -/
public theorem navier_stokes_geometric_synthesis_125
    {t₀ r k₀ k₁ E₀ lam₁ lam₂ lam₃ : ℚ} (N : ℕ)
    (ht₀ : 0 < t₀) (hr0 : 0 < r) (hr1 : r < 1)
    (hk : k₀ < k₁) (hE₀ : 0 < E₀)
    (h12 : lam₂ ≤ lam₁) (h23 : lam₃ ≤ lam₂)
    (htrace : lam₁ + lam₂ + lam₃ = 0) (hmid : lam₂ ≤ 0) :
    t₀ * (1 - r ^ N) / (1 - r) < t₀ / (1 - r) ∧
    2 * k₀ * E₀ < 2 * k₁ * E₀ ∧
    3 * lam₁ ^ 2 ≤ 2 * (lam₁ ^ 2 + lam₂ ^ 2 + lam₃ ^ 2) ∧
    0 ≤ lam₁ ^ 3 + lam₂ ^ 3 + lam₃ ^ 3 := by
  have hden : 0 < 1 - r := by linarith
  have hrN : 0 < r ^ N := pow_pos hr0 N
  have hnum : t₀ * (1 - r ^ N) < t₀ := by nlinarith
  have hlam1_nonneg : 0 ≤ lam₁ := by linarith
  have hlam3_nonpos : lam₃ ≤ 0 := by linarith
  have hlam1_eq : lam₁ = -(lam₂ + lam₃) := by linarith
  have hdiff2 : 2 * (lam₁ ^ 2 + lam₂ ^ 2 + lam₃ ^ 2) - 3 * lam₁ ^ 2 =
      (lam₂ - lam₃) ^ 2 := by
    rw [hlam1_eq]
    ring
  have hsq23 : 0 ≤ (lam₂ - lam₃) ^ 2 := sq_nonneg (lam₂ - lam₃)
  have h23prod : 0 ≤ lam₂ * lam₃ := mul_nonneg_of_nonpos_of_nonpos hmid hlam3_nonpos
  have hprod : 0 ≤ 3 * lam₁ * lam₂ * lam₃ := by
    have hmul : 0 ≤ (3 * lam₁) * (lam₂ * lam₃) :=
      mul_nonneg (by linarith) h23prod
    linarith
  have hcub : lam₁ ^ 3 + lam₂ ^ 3 + lam₃ ^ 3 - 3 * lam₁ * lam₂ * lam₃ =
      (lam₁ + lam₂ + lam₃) *
        (lam₁ ^ 2 + lam₂ ^ 2 + lam₃ ^ 2 - lam₁ * lam₂ - lam₂ * lam₃ - lam₃ * lam₁) := by
    ring
  rw [htrace] at hcub
  exact ⟨div_lt_div_of_pos_right hnum hden,
    by nlinarith,
    by linarith,
    by linarith⟩

end UniquantProofs.Step125
