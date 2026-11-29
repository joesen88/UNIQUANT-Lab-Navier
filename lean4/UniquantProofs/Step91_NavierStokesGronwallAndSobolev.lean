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
# Step 91: Discrete Gronwall Scaling and Nonlinear Convection Product Bound

Starts the final stretch toward `Step100` (`Step91`–`Step100`) by deepening
the 3D Navier-Stokes regularity chain (`Step53`, `Step61`, `Step66`, `Step71`,
`Step76`, `Step81`, `Step86`):
1. Discrete Gronwall amplification factor `(1 + α)^k`: for `0 ≤ α` and `0 ≤ y₀`,
   `y₀ ≤ (1 + α)^k * y₀` for all `k : ℕ`, and `1 ≤ (1 + α)^k`.
2. Nonlinear convection product bound: for non-negative quantities `0 ≤ A ≤ C₁`
   and `0 ≤ B ≤ C₂`, the bilinear product satisfies `0 ≤ A * B ≤ C₁ * C₂`.
-/

namespace UniquantProofs.Step91

/-- Theorem 1: Discrete Gronwall lower bound `1 ≤ (1 + α)^k` and
    `y₀ ≤ (1 + α)^k * y₀` for `0 ≤ α`, `0 ≤ y₀`, and any step count `k : ℕ`. -/
public theorem discrete_gronwall_amplification {α y₀ : ℚ} (hα : 0 ≤ α) (hy₀ : 0 ≤ y₀)
    (k : ℕ) :
    1 ≤ (1 + α) ^ k ∧ y₀ ≤ (1 + α) ^ k * y₀ := by
  have hbase : (1 : ℚ) ≤ 1 + α := by linarith
  have hpow : (1 : ℚ) ≤ (1 + α) ^ k := one_le_pow₀ hbase
  refine ⟨hpow, ?_⟩
  nlinarith

/-- Theorem 2: Bilinear convection bound `0 ≤ A * B ≤ C₁ * C₂` for
    `0 ≤ A`, `0 ≤ B`, `A ≤ C₁`, and `B ≤ C₂`. -/
public theorem bilinear_convection_bound {A B C₁ C₂ : ℚ}
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hAC : A ≤ C₁) (hBC : B ≤ C₂) :
    0 ≤ A * B ∧ A * B ≤ C₁ * C₂ := by
  have hC1 : 0 ≤ C₁ := by linarith
  have hC2 : 0 ≤ C₂ := by linarith
  exact ⟨mul_nonneg hA0 hB0, mul_le_mul hAC hBC hB0 hC1⟩

end UniquantProofs.Step91
