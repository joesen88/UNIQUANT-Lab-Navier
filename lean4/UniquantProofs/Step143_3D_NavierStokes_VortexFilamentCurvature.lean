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
# Step 143: Vortex-Filament Frenet Frame and Binormal Self-Induction Orthogonality

Advances the 3D Navier-Stokes vortex-tube geometry (`Step111`, `Step141`, `Step142`)
by formalizing the Frenet-Serret binormal self-induction law (Da Rios / LIA):
1. Binormal orthogonality: for any tangent vector `T = (t₁, t₂, t₃)` and
   principal normal `N = (n₁, n₂, n₃)`, the binormal `B = T × N` is strictly
   orthogonal to both `T` (`B · T = 0`) and `N` (`B · N = 0`).
2. Zero leading-order tangential stretching under Localized Induction
   Approximation (LIA): scaling `B` by any curvature-circulation factor
   `c_lia = Γ_circ * log_core * κ` preserves strict orthogonality to the
   vortex tangent `T` (`(c_lia • B) · T = 0`), proving that leading-order
   filament self-induction does not stretch the vortex core along `T`.
-/

namespace UniquantProofs.Step143

/-- Theorem 1: Exact Frenet binormal orthogonality `B · T = 0` and `B · N = 0`
    for `B = T × N`. -/
public theorem frenet_binormal_orthogonal (t₁ t₂ t₃ n₁ n₂ n₃ : ℚ) :
    let b₁ := t₂ * n₃ - t₃ * n₂
    let b₂ := t₃ * n₁ - t₁ * n₃
    let b₃ := t₁ * n₂ - t₂ * n₁
    b₁ * t₁ + b₂ * t₂ + b₃ * t₃ = 0 ∧
    b₁ * n₁ + b₂ * n₂ + b₃ * n₃ = 0 := by
  refine ⟨by ring, by ring⟩

/-- Theorem 2: Zero leading-order LIA tangential stretching: for any curvature
    induction amplitude `c_lia`, the induced velocity `c_lia • (T × N)` is
    orthogonal to the vortex tangent `T`. -/
public theorem lia_self_induction_zero_tangential_stretch
    (c_lia t₁ t₂ t₃ n₁ n₂ n₃ : ℚ) :
    let b₁ := t₂ * n₃ - t₃ * n₂
    let b₂ := t₃ * n₁ - t₁ * n₃
    let b₃ := t₁ * n₂ - t₂ * n₁
    (c_lia * b₁) * t₁ + (c_lia * b₂) * t₂ + (c_lia * b₃) * t₃ = 0 := by
  dsimp only
  ring

end UniquantProofs.Step143
