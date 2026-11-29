/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Step 154: Explicit 3D Laminar Directional Redirection Matrices

Provides constructive witnesses for the 3D directional redirection operators
`R : Fin 3 → Fin 3 → ℝ` required by `Step147`–`Step153`:
1. 3D identity redirection (`id3D d c = if d = c then 1 else 0`) and cyclic
   orthogonal axis redirection (`cycle3D`) both satisfy the laminar ceiling
   `∀ d, ∑ c : Fin 3, |R d c| ≤ 1` and directional conservation
   `∀ c, ∑ d : Fin 3, R d c = 1`.
2. Convex closure (`convexRedirect3D θ R₁ R₂`): for any `0 ≤ θ ≤ 1`, any
   convex combination `(1 - θ) * R₁ d c + θ * R₂ d c` of laminar 3D
   redirection matrices remains strictly laminar and impulse-conserving.
-/

namespace UniquantProofs.Step154

open Finset

/-- 3D identity directional operator `I₃`. -/
@[expose] public def id3D (d c : Fin 3) : ℝ :=
  if d = c then 1 else 0

/-- 3D cyclic orthogonal axis redirection `(x, y, z) ↦ (z, x, y)`. -/
@[expose] public def cycle3D (d c : Fin 3) : ℝ :=
  if d = c + 1 then 1 else 0

/-- Convex superposition of two 3D directional redirection operators. -/
@[expose] public def convexRedirect3D (θ : ℝ) (R₁ R₂ : Fin 3 → Fin 3 → ℝ)
    (d c : Fin 3) : ℝ :=
  (1 - θ) * R₁ d c + θ * R₂ d c

/-- Theorem 1 (Identity 3D Redirection): `id3D` satisfies both the laminar
    row bound `∑ c, |id3D d c| ≤ 1` and directional conservation `∑ d, id3D d c = 1`. -/
public theorem id3D_laminar_and_conserving :
    (∀ d : Fin 3, ∑ c : Fin 3, |id3D d c| ≤ 1) ∧
    (∀ c : Fin 3, ∑ d : Fin 3, id3D d c = 1) := by
  unfold id3D
  constructor
  · intro d
    fin_cases d <;> simp [Fin.sum_univ_three]
  · intro c
    fin_cases c <;> simp

/-- Theorem 2 (Cyclic 3D Orthogonal Redirection): `cycle3D` satisfies both the
    laminar row bound `∑ c, |cycle3D d c| ≤ 1` and directional conservation
    `∑ d, cycle3D d c = 1`. -/
public theorem cycle3D_laminar_and_conserving :
    (∀ d : Fin 3, ∑ c : Fin 3, |cycle3D d c| ≤ 1) ∧
    (∀ c : Fin 3, ∑ d : Fin 3, cycle3D d c = 1) := by
  unfold cycle3D
  constructor
  · intro d
    fin_cases d <;> simp [Fin.sum_univ_three]
  · intro c
    fin_cases c <;> simp

/-- Theorem 3 (Convex Superposition Closure): For `0 ≤ θ ≤ 1`, any convex
    combination `convexRedirect3D θ R₁ R₂` of two laminar, impulse-conserving
    3D redirection matrices is again laminar and impulse-conserving. -/
public theorem convexRedirect3D_laminar_and_conserving
    {θ : ℝ} {R₁ R₂ : Fin 3 → Fin 3 → ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hR1norm : ∀ d : Fin 3, ∑ c : Fin 3, |R₁ d c| ≤ 1)
    (hR2norm : ∀ d : Fin 3, ∑ c : Fin 3, |R₂ d c| ≤ 1)
    (hR1col : ∀ c : Fin 3, ∑ d : Fin 3, R₁ d c = 1)
    (hR2col : ∀ c : Fin 3, ∑ d : Fin 3, R₂ d c = 1) :
    (∀ d : Fin 3, ∑ c : Fin 3, |convexRedirect3D θ R₁ R₂ d c| ≤ 1) ∧
    (∀ c : Fin 3, ∑ d : Fin 3, convexRedirect3D θ R₁ R₂ d c = 1) := by
  unfold convexRedirect3D
  have h1θ : 0 ≤ 1 - θ := by linarith
  constructor
  · intro d
    calc
      ∑ c : Fin 3, |(1 - θ) * R₁ d c + θ * R₂ d c|
        ≤ ∑ c : Fin 3, (|(1 - θ) * R₁ d c| + |θ * R₂ d c|) :=
            Finset.sum_le_sum fun c _ => abs_add_le _ _
      _ = (∑ c : Fin 3, (1 - θ) * |R₁ d c|) + (∑ c : Fin 3, θ * |R₂ d c|) := by
            rw [Finset.sum_add_distrib]
            refine congrArg₂ (· + ·) ?_ ?_
            · refine Finset.sum_congr rfl fun c _ => ?_
              rw [abs_mul, abs_of_nonneg h1θ]
            · refine Finset.sum_congr rfl fun c _ => ?_
              rw [abs_mul, abs_of_nonneg hθ0]
      _ = (1 - θ) * (∑ c : Fin 3, |R₁ d c|) + θ * (∑ c : Fin 3, |R₂ d c|) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (1 - θ) * 1 + θ * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left (hR1norm d) h1θ)
              (mul_le_mul_of_nonneg_left (hR2norm d) hθ0)
      _ = 1 := by ring
  · intro c
    calc
      ∑ d : Fin 3, ((1 - θ) * R₁ d c + θ * R₂ d c)
        = (1 - θ) * (∑ d : Fin 3, R₁ d c) + θ * (∑ d : Fin 3, R₂ d c) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (1 - θ) * 1 + θ * 1 := by rw [hR1col c, hR2col c]
      _ = 1 := by ring

end UniquantProofs.Step154
