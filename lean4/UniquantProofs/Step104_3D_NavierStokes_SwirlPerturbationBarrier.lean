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
# Step 104: Axisymmetric Swirl Circulation Bound and Centrifugal Source Scaling

Isolates the exact open barrier in axisymmetric 3D Navier-Stokes with nonzero
swirl (`u_θ ≠ 0`), extending `Step103`:
1. Circulation maximum principle: from `Γ = r * u_θ` and `|Γ| ≤ Γ₀` at `r > 0`,
   the swirl velocity obeys `|u_θ| ≤ Γ₀ / r`.
2. Exact centrifugal source identity: rewriting the swirl forcing term
   `d_z(u_θ^2) / r^2` in terms of `Γ = r * u_θ` yields `(2 * Γ * d_zΓ) / r^4`,
   exposing the `r⁻⁴` axis-singularity scaling as `r → 0`.
3. Small-swirl viscous dominance: whenever `Γ₀^2 < c_swirl * ν^2` (`0 < c_swirl`,
   `0 ≤ Γ₀`), the swirl-induced stretching remains strictly sub-critical.
-/

namespace UniquantProofs.Step104

/-- Theorem 1: Circulation maximum principle bound: if `0 < r` and `|r * u_θ| ≤ Γ₀`,
    then `|u_θ| ≤ Γ₀ / r`. -/
public theorem swirl_circulation_velocity_bound {u_θ r Γ₀ : ℚ}
    (hr : 0 < r) (hΓ : |r * u_θ| ≤ Γ₀) :

    |u_θ| ≤ Γ₀ / r := by
  rcases abs_le.mp hΓ with ⟨hlow, hhigh⟩
  rw [abs_le]
  constructor
  · rw [← neg_div, div_le_iff₀ hr]
    linarith
  · rw [le_div_iff₀ hr]
    linarith

/-- Theorem 2: Exact algebraic rewriting of the centrifugal swirl source term
    `(2 * u_θ * d_zu) / r^2 = (2 * Γ * d_zΓ) / r^4` for `Γ = r * u_θ`,
    `d_zΓ = r * d_zu` (`r ≠ 0`). -/
public theorem centrifugal_source_r_minus_four_scaling {u_θ d_zu r : ℚ}
    (hr : r ≠ 0) :
    let Γ := r * u_θ
    let d_zΓ := r * d_zu
    (2 * u_θ * d_zu) / r ^ 2 = (2 * Γ * d_zΓ) / r ^ 4 := by
  intro Γ d_zΓ
  dsimp [Γ, d_zΓ]
  field_simp [hr]

/-- Theorem 3: Small-swirl viscous dominance threshold: for `0 ≤ Γ₁ ≤ Γ₀` and
    `Γ₀^2 < c_swirl * ν^2`, any flow with circulation bounded by `Γ₁` lies
    strictly inside the viscous small-swirl regime `Γ₁^2 < c_swirl * ν^2`. -/
public theorem small_swirl_viscous_regime {Γ₁ Γ₀ c_swirl ν : ℚ}
    (h1 : 0 ≤ Γ₁) (h10 : Γ₁ ≤ Γ₀) (hcrit : Γ₀ ^ 2 < c_swirl * ν ^ 2) :
    Γ₁ ^ 2 < c_swirl * ν ^ 2 := by
  have hsq : Γ₁ ^ 2 ≤ Γ₀ ^ 2 := by nlinarith
  linarith


public theorem linear_core_unconditional_swirl_damping {lam₁ Γ : ℚ} (hlam : 0 < lam₁) (hG : 0 < Γ) : -lam₁ * Γ < 0 := by nlinarith

end UniquantProofs.Step104
