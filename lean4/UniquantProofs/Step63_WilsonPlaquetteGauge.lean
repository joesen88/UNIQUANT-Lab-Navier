/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Tactic.Ring

/-!
# Step 63: Non-Abelian Wilson Plaquette Gauge Invariance (Yang-Mills Lattice Core)

Connects the three-anchor loop-closure structure (`Step52`) to non-abelian
lattice gauge theory (*Millennium-Stufenprogramm*):
1. Under local vertex gauge transformations `U'_{ij} = g_i * U_{ij} * g_j⁻¹`,
   a closed 4-link Wilson plaquette `P = U₁₂ * U₂₃ * U₃₄ * U₄₁` transforms
   covariantly as `P' = g₁ * P * g₁⁻¹` for any non-commutative ring `R`.
2. For any cyclic trace functional `tr(A * B) = tr(B * A)`, the plaquette
   observable `tr(P') = tr(P)` is strictly gauge-invariant.
3. In the flat vacuum (`U_{ij} = 1`), the plaquette loop equals `1` and the
   Wilson action density `β * (1 - tr(1))` vanishes identically when `tr(1) = 1`.
-/

namespace UniquantProofs.Step63

/-- Transformed 4-link Wilson plaquette under local vertex gauge elements
    `g₁, g₂, g₃, g₄` and their left inverses `g₁i, g₂i, g₃i, g₄i`. -/
public def gaugeTransformedPlaquette {R : Type*} [Ring R]
    (U₁₂ U₂₃ U₃₄ U₄₁ g₁ g₂ g₃ g₄ g₁i g₂i g₃i g₄i : R) : R :=
  (g₁ * U₁₂ * g₂i) * (g₂ * U₂₃ * g₃i) * (g₃ * U₃₄ * g₄i) * (g₄ * U₄₁ * g₁i)

/-- Theorem 1: Internal vertex gauge factors cancel identically around any
    closed 4-link plaquette, yielding covariant conjugation `g₁ * P * g₁i`. -/
public theorem wilson_plaquette_gauge_covariance {R : Type*} [Ring R]
    (U₁₂ U₂₃ U₃₄ U₄₁ g₁ g₂ g₃ g₄ g₁i g₂i g₃i g₄i : R)
    (h2 : g₂i * g₂ = 1) (h3 : g₃i * g₃ = 1) (h4 : g₄i * g₄ = 1) :
    gaugeTransformedPlaquette U₁₂ U₂₃ U₃₄ U₄₁ g₁ g₂ g₃ g₄ g₁i g₂i g₃i g₄i =
      g₁ * (U₁₂ * U₂₃ * U₃₄ * U₄₁) * g₁i := by
  unfold gaugeTransformedPlaquette
  calc
    (g₁ * U₁₂ * g₂i) * (g₂ * U₂₃ * g₃i) * (g₃ * U₃₄ * g₄i) * (g₄ * U₄₁ * g₁i)
        = g₁ * U₁₂ * (g₂i * g₂) * U₂₃ * (g₃i * g₃) * U₃₄ * (g₄i * g₄) * U₄₁ * g₁i := by
          simp only [mul_assoc]
    _ = g₁ * U₁₂ * 1 * U₂₃ * 1 * U₃₄ * 1 * U₄₁ * g₁i := by
          rw [h2, h3, h4]
    _ = g₁ * (U₁₂ * U₂₃ * U₃₄ * U₄₁) * g₁i := by
          simp only [mul_one, mul_assoc]

/-- Theorem 2: Any cyclic trace functional `tr` (`∀ A B, tr (A * B) = tr (B * A)`)
    renders the Wilson plaquette observable strictly gauge-invariant. -/
public theorem wilson_plaquette_trace_invariant {R α : Type*} [Ring R]
    (tr : R → α) (htr : ∀ A B : R, tr (A * B) = tr (B * A))
    (P g₁ g₁i : R) (h1 : g₁i * g₁ = 1) :
    tr (g₁ * P * g₁i) = tr P := by
  calc
    tr (g₁ * P * g₁i) = tr ((g₁ * P) * g₁i) := rfl
    _ = tr (g₁i * (g₁ * P)) := htr (g₁ * P) g₁i
    _ = tr ((g₁i * g₁) * P) := by simp only [mul_assoc]
    _ = tr (1 * P) := by rw [h1]
    _ = tr P := by simp only [one_mul]

/-- Theorem 3: In the flat vacuum configuration (`U_{ij} = 1`) with normalized
    trace `tr 1 = 1`, the Wilson action density `β * (1 - tr P)` vanishes. -/
public theorem flat_vacuum_wilson_action_zero {R : Type*} [Ring R]
    (tr : R → ℚ) (htr1 : tr 1 = 1) (β : ℚ) :
    β * (1 - tr ((1 : R) * 1 * 1 * 1)) = 0 := by
  simp only [mul_one, htr1]
  ring

end UniquantProofs.Step63
