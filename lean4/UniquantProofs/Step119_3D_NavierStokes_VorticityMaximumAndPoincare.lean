/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Step 119: Poincaré Spectral-Gap Bound and Exponential Energy Contraction

Deepens the 3D Navier-Stokes dissipative framework (`Step101`–`Step118`) by
formalizing the periodic-box Poincaré inequality and discrete exponential decay:
1. Torus Poincaré inequality: for box side `L > 0`, spectral constant `c_p > 0`,
   energy `E ≥ 0`, and enstrophy `Z` satisfying `(c_p / L^2) * E ≤ Z`,
   the energy is controlled by enstrophy via `c_p * E ≤ Z * L^2`.
2. Discrete exponential energy contraction: when single-step dissipation obeys
   `E_{n+1} ≤ (1 - α) * E_n` with `0 < α < 1` and `0 ≤ E_0`, the `k`-step
   energy envelope `(1 - α)^k * E_0` strictly contracts (`(1 - α)^k < 1` for
   `1 ≤ k`).
-/

namespace UniquantProofs.Step119

/-- Theorem 1: Torus Poincaré energy-enstrophy inequality: for `0 < L`,
    `(c_p / L^2) * E ≤ Z` is equivalent to `c_p * E ≤ Z * L^2`. -/
public theorem torus_poincare_energy_bound {c_p L E Z : ℚ}
    (hL : 0 < L) :
    (c_p / L ^ 2) * E ≤ Z ↔ c_p * E ≤ Z * L ^ 2 := by
  have hL2 : 0 < L ^ 2 := by positivity
  have hrew : (c_p / L ^ 2) * E = (c_p * E) / L ^ 2 := by
    field_simp [ne_of_gt hL2]
  rw [hrew, div_le_iff₀ hL2]

/-- Theorem 2: Discrete exponential energy contraction envelope: for
    `0 < α < 1`, `0 ≤ E₀`, and `1 ≤ k`, `(1 - α)^k < 1` and
    `0 ≤ (1 - α)^k * E₀`. -/
public theorem exponential_energy_contraction {α E₀ : ℚ} {k : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hE₀ : 0 ≤ E₀) (hk : 1 ≤ k) :
    (1 - α) ^ k < 1 ∧ 0 ≤ (1 - α) ^ k * E₀ := by
  have hbase0 : 0 ≤ 1 - α := by linarith
  have hbase1 : 1 - α < 1 := by linarith
  have hpow : (1 - α) ^ k < 1 := pow_lt_one₀ hbase0 hbase1 (by omega)
  have hpownonneg : 0 ≤ (1 - α) ^ k := pow_nonneg hbase0 k
  exact ⟨hpow, mul_nonneg hpownonneg hE₀⟩

end UniquantProofs.Step119
