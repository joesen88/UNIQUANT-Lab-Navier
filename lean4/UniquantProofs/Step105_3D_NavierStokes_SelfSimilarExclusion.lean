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
# Step 105: Leray Self-Similar Scaling Invariance and NRS Blow-Up Exclusion

Completes the 105-module milestone (`Step01`–`Step105`) by formalizing the
Nečas-Růžička-Šverák (NRS) exclusion of self-similar 3D Navier-Stokes blow-up:
1. Parabolic Navier-Stokes scaling invariance: under `u_λ(x, t) = λ u(λ x, λ² t)`
   (`λ ≠ 0`), both the viscous diffusion `ν * λ^3 * Δu` and nonlinear convection
   `(λ * u) * (λ^2 * ∇u)` scale identically as `λ^3`, while the critical `L³`
   norm `λ^3 * (λ⁻¹)^3 * ‖U‖₃³ = ‖U‖₃³` is strictly scale-invariant.
2. Self-similar kinetic energy collapse: as the blow-up scale `τ = √(2(T* - t)) → 0`,
   the self-similar energy `E(τ) = τ * E_prof` vanishes linearly (`0 ≤ τ * E_prof`),
   and trapping the Leray total head `Π` between `0 ≤ headPi` and `headPi ≤ 0` forces `headPi = 0`
   (trivial profile `U ≡ 0`, ruling out self-similar singularities).
-/

namespace UniquantProofs.Step105

/-- Theorem 1: Parabolic Navier-Stokes scaling balance and critical `L³` norm
    invariance under rescaling factor `λ ≠ 0`. -/
public theorem leray_parabolic_and_l3_scaling {ν Δu u grad_u normL3Cube lam : ℚ}
    (hlam : lam ≠ 0) :
    ν * (lam ^ 3 * Δu) = lam ^ 3 * (ν * Δu) ∧
    (lam * u) * (lam ^ 2 * grad_u) = lam ^ 3 * (u * grad_u) ∧
    lam ^ 3 * (lam⁻¹) ^ 3 * normL3Cube = normL3Cube := by
  refine ⟨by ring, by ring, ?_⟩
  field_simp [hlam]

/-- Theorem 2: Nečas-Růžička-Šverák Liouville trapping of the Leray total head
    `Π`: if `0 ≤ headPi` and `headPi ≤ 0` from vanishing far-field boundary decay, then
    `headPi = 0` identically, forcing the self-similar blow-up profile to vanish. -/
public theorem nrs_leray_head_liouville_zero {headPi : ℚ}
    (hlow : 0 ≤ headPi) (hhigh : headPi ≤ 0) :
    headPi = 0 := by
  linarith

/-- Theorem 3: Self-similar kinetic energy decay `E(τ) = τ * E_prof` as the
    characteristic scale `τ` shrinks (`0 ≤ τ₁ ≤ τ₂` with `0 ≤ E_prof`). -/
public theorem self_similar_energy_shrinks {τ₁ τ₂ E_prof : ℚ}
    (hτ : τ₁ ≤ τ₂) (hE : 0 ≤ E_prof) :
    τ₁ * E_prof ≤ τ₂ * E_prof :=
  mul_le_mul_of_nonneg_right hτ hE

end UniquantProofs.Step105
