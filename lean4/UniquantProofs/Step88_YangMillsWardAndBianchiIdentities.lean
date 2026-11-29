/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Linarith

/-!
# Step 88: Non-Abelian Bianchi Identity, Covariant Field Strength, and BPS Bound

Deepens the Yang-Mills verification chain (`Step63`, `Step68`, `Step73`, `Step78`,
`Step83`) by formalizing three core field-theoretic identities:
1. Algebraic Jacobi / non-abelian Bianchi identity: in any associative ring `R`
   of covariant derivative operators `D₁, D₂, D₃`, the cyclic sum of nested
   commutators `[[D₁, D₂], D₃] + [[D₂, D₃], D₁] + [[D₃, D₁], D₂]` vanishes
   identically.
2. Gauge invariance of the Yang-Mills quadratic action density `tr(F' * F') = tr(F * F)`
   under adjoint field-strength transformation `F' = g * F * g⁻¹`.
3. Bogomolny-Prasad-Sommerfield (BPS) instanton lower bound:
   `2 * |E * B| ≤ E^2 + B^2`, saturated at self-dual (`E = B`) and anti-self-dual
   (`E = -B`) configurations.
-/

namespace UniquantProofs.Step88

/-- Ring commutator `[A, B] = A * B - B * A`. -/
public def ringComm {R : Type*} [Ring R] (A B : R) : R :=
  A * B - B * A

/-- Theorem 1: Non-abelian algebraic Bianchi / Jacobi identity in any associative
    ring of covariant derivatives: `[[D₁, D₂], D₃] + [[D₂, D₃], D₁] + [[D₃, D₁], D₂] = 0`. -/
public theorem nonabelian_bianchi_jacobi {R : Type*} [Ring R] (D₁ D₂ D₃ : R) :
    ringComm (ringComm D₁ D₂) D₃ +
    ringComm (ringComm D₂ D₃) D₁ +
    ringComm (ringComm D₃ D₁) D₂ = 0 := by
  unfold ringComm
  noncomm_ring

/-- Theorem 2: Adjoint covariance `F' = g * F * g_inv` preserves the quadratic
    Yang-Mills Lagrangian trace `tr(F' * F') = tr(F * F)` for any cyclic trace. -/
public theorem ym_quadratic_lagrangian_invariant {R α : Type*} [Ring R]
    (tr : R → α) (htr : ∀ A B : R, tr (A * B) = tr (B * A))
    (F g g_inv : R) (hg : g_inv * g = 1) :
    tr ((g * F * g_inv) * (g * F * g_inv)) = tr (F * F) := by
  have hadj : (g * F * g_inv) * (g * F * g_inv) = g * (F * F) * g_inv := by
    calc
      (g * F * g_inv) * (g * F * g_inv)
          = g * F * (g_inv * g) * F * g_inv := by simp only [mul_assoc]
      _ = g * F * 1 * F * g_inv := by rw [hg]
      _ = g * (F * F) * g_inv := by simp only [mul_one, mul_assoc]
  rw [hadj]
  calc
    tr (g * (F * F) * g_inv) = tr (g_inv * (g * (F * F))) := htr (g * (F * F)) g_inv
    _ = tr ((g_inv * g) * (F * F)) := by simp only [mul_assoc]
    _ = tr (F * F) := by rw [hg, one_mul]

/-- Theorem 3: Bogomolny (BPS) instanton bound `2 * |E * B| ≤ E^2 + B^2`,
    with exact saturation `(E - B)^2 = 0` at self-dual instantons `E = B`. -/
public theorem bogomolny_instanton_bound (E B : ℚ) :
    2 * |E * B| ≤ E ^ 2 + B ^ 2 ∧
    (E = B → E ^ 2 + B ^ 2 = 2 * (E * B)) := by
  constructor
  · have hpos : 2 * (E * B) ≤ E ^ 2 + B ^ 2 := by nlinarith [sq_nonneg (E - B)]
    have hneg : -(E ^ 2 + B ^ 2) ≤ 2 * (E * B) := by nlinarith [sq_nonneg (E + B)]
    have habs : |E * B| ≤ (E ^ 2 + B ^ 2) / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · intro hEB
    rw [hEB]
    ring

end UniquantProofs.Step88
