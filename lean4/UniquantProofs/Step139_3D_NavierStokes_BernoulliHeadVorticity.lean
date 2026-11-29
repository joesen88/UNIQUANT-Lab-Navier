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
# Step 139: Lamb-Vector Orthogonality and Bernoulli Total-Head Regularity

Advances the 3D Navier-Stokes pressure-vorticity theory (`Step136`–`Step138`) by
formalizing the rotational Lamb-vector identity and Bernoulli head `H = p + |u|^2 / 2`:
1. Exact 3D cross-product orthogonality: for any 3D vectors `ω = (ω₁, ω₂, ω₃)`
   and `u = (u₁, u₂, u₃)`, the Lamb vector `L = ω × u` is strictly orthogonal
   to both `u` and `ω` (`⟨L, u⟩ = 0` and `⟨L, ω⟩ = 0`), performing zero
   kinetic-energy work.
2. Bernoulli total-head ceiling: for `H = p + uSq / 2` with `p ≤ p_max` and
   `uSq ≤ uSq_max`, the Bernoulli head obeys `H ≤ p_max + uSq_max / 2`.
-/

namespace UniquantProofs.Step139

/-- Bernoulli total head `H = p + uSq / 2`. -/
public def bernoulliTotalHead (p uSq : ℚ) : ℚ :=
  p + uSq / 2

/-- Theorem 1: Exact 3D Lamb-vector orthogonality: for all `ω₁, ω₂, ω₃, u₁, u₂, u₃ : ℚ`,
    the cross product `L = (ω₂*u₃ - ω₃*u₂, ω₃*u₁ - ω₁*u₃, ω₁*u₂ - ω₂*u₁)`
    satisfies `L · u = 0` and `L · ω = 0` identically. -/
public theorem lamb_vector_orthogonal_to_velocity_and_vorticity
    (ω₁ ω₂ ω₃ u₁ u₂ u₃ : ℚ) :
    (ω₂ * u₃ - ω₃ * u₂) * u₁ + (ω₃ * u₁ - ω₁ * u₃) * u₂ + (ω₁ * u₂ - ω₂ * u₁) * u₃ = 0 ∧
    (ω₂ * u₃ - ω₃ * u₂) * ω₁ + (ω₃ * u₁ - ω₁ * u₃) * ω₂ + (ω₁ * u₂ - ω₂ * u₁) * ω₃ = 0 := by
  refine ⟨by ring, by ring⟩

/-- Theorem 2: Monotone Bernoulli total-head ceiling: from `p ≤ p_max` and
    `uSq ≤ uSq_max`, `bernoulliTotalHead p uSq ≤ bernoulliTotalHead p_max uSq_max`. -/
public theorem bernoulli_total_head_ceiling
    {p p_max uSq uSq_max : ℚ}
    (hp : p ≤ p_max) (hu : uSq ≤ uSq_max) :
    bernoulliTotalHead p uSq ≤ bernoulliTotalHead p_max uSq_max := by
  unfold bernoulliTotalHead
  linarith

end UniquantProofs.Step139
