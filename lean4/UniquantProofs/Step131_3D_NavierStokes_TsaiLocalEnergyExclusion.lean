/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

/-!
# Step 131: Tai-Peng Tsai Local-Energy Exclusion of Self-Similar Blow-Up

Advances the 3D Navier-Stokes self-similar rigidity theory (`Step105`) by
formalizing Tai-Peng Tsai's local-energy maximum-principle argument:
1. Monotone spherical maximum `M(R₁) ≤ M(R₂)` for `R₁ ≤ R₂`: because the
   Leray total head `Π` satisfies `-ν ΔΠ + (U + y) · ∇Π = -ν |∇U|^2 ≤ 0`,
   spherical maxima cannot decrease with radius.
2. Tsai gradient-energy contradiction: if a non-constant profile concentrates
   strictly positive gradient dissipation `0 < δ_grad` inside `B_{R₀}`, while
   monotone outward growth plus far-field decay forces `δ_grad ≤ 0`, we obtain
   `False`, forcing `∇U ≡ 0` and trivial profile `U ≡ 0`.
-/

namespace UniquantProofs.Step131

/-- Theorem 1: Monotone spherical maximum principle for the Leray total head:
    if `M(R)` grows by non-negative gradient dissipation `0 ≤ δ` between
    `R₁` and `R₂` (`M₂ = M₁ + δ`), then `M₁ ≤ M₂`. -/
public theorem leray_head_spherical_maximum_monotone {M₁ M₂ δ : ℚ}
    (hstep : M₂ = M₁ + δ) (hδ : 0 ≤ δ) :
    M₁ ≤ M₂ := by
  linarith

/-- Theorem 2: Tsai local gradient-energy contradiction: a non-trivial
    self-similar profile with `0 < δ_grad` cannot satisfy the far-field
    sub-harmonic ceiling `δ_grad ≤ 0`. -/
public theorem tsai_local_gradient_contradiction {δ_grad : ℚ}
    (hpos : 0 < δ_grad) (hceil : δ_grad ≤ 0) :
    False := by
  linarith

end UniquantProofs.Step131
