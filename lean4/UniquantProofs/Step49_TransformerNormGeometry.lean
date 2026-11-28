/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-!
# Step 49: Transformer Normalization Geometry and Closed-Form 2x2 ZCA Whitening

Formalizes three geometric identities from *Transformer-Architekturen &
Normalisierung*:
1. Orthogonal gradient updates (`⟨g, w⟩ = 0`) yield exact Pythagorean weight
   norm growth `‖w - η g‖² = ‖w‖² + η² ‖g‖²` without weight decay.
2. Under decoupled weight decay `λ`, norm equilibrium `(1 - η λ)² R² + η² G² = R²`
   fixes the squared angular step `(η G / R)² = 2 η λ - η² λ²`.
3. Closed-form Cayley-Hamilton square root `W = (V + s I) / t` for symmetric
   `2 × 2` ZCA whitening matrices satisfies `W² = V` whenever `s² = det(V)`
   and `t² = tr(V) + 2 s`.
-/

namespace UniquantProofs.Step49

/-- Theorem 1: Pythagorean norm growth under orthogonal gradient step `⟨g, w⟩ = 0`. -/
public theorem orthogonal_step_norm_sq {wSq gSq gw η : ℚ} (horth : gw = 0) :
    (wSq - 2 * η * gw + η ^ 2 * gSq) = wSq + η ^ 2 * gSq := by
  rw [horth]
  ring

/-- Theorem 2: Spherical Motion Dynamics equilibrium condition with weight decay `λ`:
    `(1 - η * λ)² * wSq + η² * gSq = wSq` determines `η² * gSq = (2 * η * λ - η² * λ²) * wSq`. -/
public theorem spherical_equilibrium_step_sq {wSq gSq η lam : ℚ}
    (heq : (1 - η * lam) ^ 2 * wSq + η ^ 2 * gSq = wSq) :
    η ^ 2 * gSq = (2 * η * lam - η ^ 2 * lam ^ 2) * wSq := by
  linear_combination heq

/-- Symmetric `2 × 2` matrix represented by `(v₁₁, v₁₂, v₂₂)`. -/
public structure Sym2x2 where
  v11 : ℚ
  v12 : ℚ
  v22 : ℚ

/-- Matrix square of a symmetric `2 × 2` matrix. -/
public def symSq (M : Sym2x2) : Sym2x2 where
  v11 := M.v11 ^ 2 + M.v12 ^ 2
  v12 := M.v12 * (M.v11 + M.v22)
  v22 := M.v12 ^ 2 + M.v22 ^ 2

/-- Closed-form ZCA candidate `W = (V + s I) / t`. -/
public def zcaRootCandidate (V : Sym2x2) (s t : ℚ) : Sym2x2 where
  v11 := (V.v11 + s) / t
  v12 := V.v12 / t
  v22 := (V.v22 + s) / t

/-- Theorem 3: Cayley-Hamilton closed-form `2 × 2` matrix square root:
    if `s² = v₁₁ v₂₂ - v₁₂²` and `t² = v₁₁ + v₂₂ + 2 s` with `t ≠ 0`,
    then `((V + s I) / t)² = V`. -/
public theorem zca_2x2_closed_form_root (V : Sym2x2) {s t : ℚ}
    (hs : s ^ 2 = V.v11 * V.v22 - V.v12 ^ 2)
    (ht : t ^ 2 = V.v11 + V.v22 + 2 * s)
    (ht_ne : t ≠ 0) :
    symSq (zcaRootCandidate V s t) = V := by
  unfold symSq zcaRootCandidate
  cases V with
  | mk v11 v12 v22 =>
    simp only [Sym2x2.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · field_simp [ht_ne]
      rw [ht]
      linear_combination hs
    · field_simp [ht_ne]
      rw [ht]
      ring
    · field_simp [ht_ne]
      rw [ht]
      linear_combination hs

end UniquantProofs.Step49
