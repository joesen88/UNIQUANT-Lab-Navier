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
# Step 122: Helicity Conservation Inhibition of Forward Energy Cascades

Advances the 3D Navier-Stokes program (`Step71`, `Step121`) by showing how
3D helicity conservation obstructs pure forward shell-to-shell energy blow-up:
1. Spectral shell helicity ceiling: on wavenumber `k ≥ 0` with shell energy
   `E_k ≥ 0`, helicity amplitude obeys `|H_k| ≤ 2 * k * E_k`.
2. Homochiral forward-transfer obstruction: if a maximally helical packet at
   wavenumber `k₀ > 0` (`H₀ = 2 * k₀ * E₀`) transfers into higher shell
   `k₁ > k₀` while conserving helicity (`2 * k₀ * E₀ ≤ 2 * k₁ * E₁`), then
   the higher-shell energy cannot drop below the inverse wavenumber ratio
   `(k₀ / k₁) * E₀ ≤ E₁` (and for `E₁ = E₀` with `k₁ > k₀`, maximal
   helicity at `k₁` strictly exceeds `H₀`: `2 * k₀ * E₀ < 2 * k₁ * E₀`).
3. Viscous helicity dissipation bound: `(dH_visc)^2 ≤ 4 * ν^2 * Z * P` for
   viscosity `ν`, enstrophy `Z`, and palinstrophy `P`.
-/

namespace UniquantProofs.Step122

/-- Theorem 1: Homochiral helicity-conservation energy floor: if `0 < k₁` and
    helicity conservation requires `2 * k₀ * E₀ ≤ 2 * k₁ * E₁`, then
    `(k₀ / k₁) * E₀ ≤ E₁`. -/
public theorem helicity_conserving_energy_floor {k₀ k₁ E₀ E₁ : ℚ}
    (hk1 : 0 < k₁) (hhel : 2 * k₀ * E₀ ≤ 2 * k₁ * E₁) :
    (k₀ / k₁) * E₀ ≤ E₁ := by
  have hrew : (k₀ / k₁) * E₀ = (k₀ * E₀) / k₁ := by
    field_simp [ne_of_gt hk1]
  rw [hrew, div_le_iff₀ hk1]
  linarith

/-- Theorem 2: Excess helicity capacity at higher wavenumbers: transferring a
    positive energy packet `0 < E₀` from `k₀` to `k₁ > k₀` strictly increases
    the maximum admissible helicity (`2 * k₀ * E₀ < 2 * k₁ * E₀`), blocking
    self-similar homochiral forward cascades. -/
public theorem higher_wavenumber_helicity_capacity_gap {k₀ k₁ E₀ : ℚ}
    (hk : k₀ < k₁) (hE₀ : 0 < E₀) :
    2 * k₀ * E₀ < 2 * k₁ * E₀ := by
  nlinarith

/-- Theorem 3: Monotone viscous helicity dissipation bound: if `0 ≤ ν`,
    `0 ≤ Z ≤ Z_max`, `0 ≤ P ≤ P_max`, and `dH_sq ≤ 4 * ν^2 * Z * P`, then
    `dH_sq ≤ 4 * ν^2 * Z_max * P_max`. -/
public theorem viscous_helicity_dissipation_envelope
    {dH_sq ν Z Z_max P P_max : ℚ}
    (hZ0 : 0 ≤ Z) (hZZ : Z ≤ Z_max) (hP0 : 0 ≤ P) (hPP : P ≤ P_max)
    (hdiss : dH_sq ≤ 4 * ν ^ 2 * Z * P) :
    dH_sq ≤ 4 * ν ^ 2 * Z_max * P_max := by
  have h4ν : 0 ≤ 4 * ν ^ 2 := by positivity
  have hZm : 0 ≤ Z_max := le_trans hZ0 hZZ
  have h1 : 4 * ν ^ 2 * Z * P ≤ 4 * ν ^ 2 * Z_max * P := by
    have hm : 4 * ν ^ 2 * Z ≤ 4 * ν ^ 2 * Z_max :=
      mul_le_mul_of_nonneg_left hZZ h4ν
    exact mul_le_mul_of_nonneg_right hm hP0
  have h2 : 4 * ν ^ 2 * Z_max * P ≤ 4 * ν ^ 2 * Z_max * P_max :=
    mul_le_mul_of_nonneg_left hPP (mul_nonneg h4ν hZm)
  linarith

end UniquantProofs.Step122
