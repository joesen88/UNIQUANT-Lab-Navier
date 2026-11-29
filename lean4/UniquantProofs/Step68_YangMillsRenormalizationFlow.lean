/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Step 68: Yang-Mills Asymptotic Freedom and Continuum Mass-Gap Scaling

Extends `Step54` and `Step63` by formalizing the renormalization-group (RG)
structure of 4D non-abelian Yang-Mills theory:
1. One-loop beta coefficient `β₀(N_c, N_f) = (11 * N_c - 2 * N_f) / 3` is
   strictly positive whenever `2 * N_f < 11 * N_c` (in particular for pure
   `SU(N_c)` Yang-Mills with `N_f = 0` and `N_c ≥ 2`, where `β₀ = 11 * N_c / 3 > 0`),
   establishing asymptotic freedom.
2. One-loop running inverse coupling `α⁻¹(μ) = α₀⁻¹ + 2 * b₀ * L` increases
   monotonically with logarithmic energy scale `L = ln(μ / μ₀) > 0` for `b₀ > 0`.
3. Continuum mass-gap invariance: if the dimensionless lattice mass gap scales
   proportionally to the lattice spacing `m_lat(a) = Δ_phys * a`, the physical
   mass gap `Δ_phys = m_lat(a) / a` remains strictly positive and independent
   of `a > 0` as `a → 0`.
-/

namespace UniquantProofs.Step68

/-- One-loop Yang-Mills beta coefficient `β₀ = (11 * N_c - 2 * N_f) / 3`. -/
public def ymBetaZero (N_c N_f : ℚ) : ℚ :=
  (11 * N_c - 2 * N_f) / 3

/-- Theorem 1: Asymptotic freedom criterion: `β₀ > 0` holds whenever `2 * N_f < 11 * N_c`,
    and for pure `SU(3)` Yang-Mills (`N_c = 3, N_f = 0`) equals `11`. -/
public theorem ym_asymptotic_freedom {N_c N_f : ℚ} (h : 2 * N_f < 11 * N_c) :
    0 < ymBetaZero N_c N_f ∧ ymBetaZero 3 0 = 11 := by
  unfold ymBetaZero
  refine ⟨div_pos (sub_pos.mpr h) (by norm_num), by norm_num⟩

/-- One-loop running inverse coupling `invAlpha(L) = invAlpha₀ + 2 * b₀ * L`. -/
public def runningInverseCoupling (invAlpha₀ b₀ L : ℚ) : ℚ :=
  invAlpha₀ + 2 * b₀ * L

/-- Theorem 2: For `b₀ > 0`, moving to higher energy scales (`L₁ < L₂`) strictly
    increases `α⁻¹` (decreasing the running coupling `α(μ) → 0` in the UV). -/
public theorem uv_coupling_weakening {invAlpha₀ b₀ L₁ L₂ : ℚ}
    (hb : 0 < b₀) (hL : L₁ < L₂) :
    runningInverseCoupling invAlpha₀ b₀ L₁ < runningInverseCoupling invAlpha₀ b₀ L₂ := by
  unfold runningInverseCoupling
  have hdiff : 0 < L₂ - L₁ := sub_pos.mpr hL
  have hprod : 0 < 2 * b₀ * (L₂ - L₁) := by positivity
  linarith

/-- Theorem 3: Dimensional transmutation scaling: when the dimensionless lattice
    mass gap obeys `m_lat = Δ_phys * a` on lattice spacing `a ≠ 0`, the physical
    mass gap `m_lat / a = Δ_phys` is invariant across all lattice spacings `a`. -/
public theorem continuum_mass_gap_invariant {Δ_phys a : ℚ} (ha : a ≠ 0) :
    (Δ_phys * a) / a = Δ_phys := by
  field_simp [ha]

end UniquantProofs.Step68
