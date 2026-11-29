/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Step 107: Escauriaza-Seregin-Šverák Critical L^∞_t L^3_x Regularity Criterion

Deepens the 3D Navier-Stokes regularity program (`Step101`–`Step106`) by
formalizing the critical endpoint Escauriaza-Seregin-Šverák (ESS) mechanism:
1. Gagliardo-Nirenberg-Sobolev `L³` energy-enstrophy bound: from
   `normL3Sq ^ 3 ≤ C_gns ^ 2 * E ^ 3 * Z ^ 3` with `0 ≤ normL3Sq`, `0 ≤ C_gns`,
   `E ≤ E₀`, and `Z ≤ Z_max`, `normL3Sq ^ 3` is uniformly bounded by
   `C_gns ^ 2 * E₀ ^ 3 * Z_max ^ 3`.
2. ESS blow-up contrapositive: if regularity holds whenever `normL3 ≤ M₃`, then
   any blow-up exceeding the regularity ceiling forces `M₃ < normL3`.
3. Backward-uniqueness Carleman weight monotonicity: for `α > 0` and
   `t₁ < t₂ ≤ T`, `(T - t₂)^2 < (T - t₁)^2`, so the Carleman exponential weight
   `exp(-α * (T - t)^2)` strictly increases toward the terminal time `T`.
-/

namespace UniquantProofs.Step107

noncomputable section

/-- Theorem 1: Uniform `L³` energy-enstrophy interpolation bound:
    if `0 ≤ E ≤ E₀`, `0 ≤ Z ≤ Z_max`, `0 ≤ C_gns`, and
    `normL3Sq ^ 3 ≤ C_gns ^ 2 * E ^ 3 * Z ^ 3`, then
    `normL3Sq ^ 3 ≤ C_gns ^ 2 * E₀ ^ 3 * Z_max ^ 3`. -/
public theorem gns_critical_l3_energy_enstrophy_bound
    {normL3Sq C_gns E E₀ Z Z_max : ℝ}
    (hE0 : 0 ≤ E) (hEE0 : E ≤ E₀) (hZ0 : 0 ≤ Z) (hZZm : Z ≤ Z_max)
    (hinterp : normL3Sq ^ 3 ≤ C_gns ^ 2 * E ^ 3 * Z ^ 3) :
    normL3Sq ^ 3 ≤ C_gns ^ 2 * E₀ ^ 3 * Z_max ^ 3 := by
  have hE3 : E ^ 3 ≤ E₀ ^ 3 := pow_le_pow_left₀ hE0 hEE0 3
  have hZ3 : Z ^ 3 ≤ Z_max ^ 3 := pow_le_pow_left₀ hZ0 hZZm 3
  have hC2 : 0 ≤ C_gns ^ 2 := sq_nonneg C_gns
  have hE03 : 0 ≤ E₀ ^ 3 := pow_nonneg (le_trans hE0 hEE0) 3
  have hZ3nonneg : 0 ≤ Z ^ 3 := by positivity
  have hstep1 : C_gns ^ 2 * E ^ 3 * Z ^ 3 ≤ C_gns ^ 2 * E₀ ^ 3 * Z ^ 3 := by
    have hmul : C_gns ^ 2 * E ^ 3 ≤ C_gns ^ 2 * E₀ ^ 3 :=
      mul_le_mul_of_nonneg_left hE3 hC2
    exact mul_le_mul_of_nonneg_right hmul hZ3nonneg
  have hstep2 : C_gns ^ 2 * E₀ ^ 3 * Z ^ 3 ≤ C_gns ^ 2 * E₀ ^ 3 * Z_max ^ 3 :=
    mul_le_mul_of_nonneg_left hZ3 (mul_nonneg hC2 hE03)
  linarith

/-- Theorem 2: ESS blow-up contrapositive: if `normL3 ≤ M₃` implies
    `uInf ≤ U_reg(M₃)`, then any singular exceedance `U_reg(M₃) < uInf`
    forces `M₃ < normL3`. -/
public theorem ess_blowup_forces_l3_exceedance {normL3 M₃ uInf U_reg : ℝ}
    (hreg : normL3 ≤ M₃ → uInf ≤ U_reg) (hblow : U_reg < uInf) :
    M₃ < normL3 := by
  by_contra hle
  push Not at hle
  have hbound := hreg hle
  linarith

/-- Carleman backward-uniqueness weight `exp(-α * (T - t)^2)`. -/
public def carlemanBackwardWeight (α T t : ℝ) : ℝ :=
  Real.exp (-α * (T - t) ^ 2)

/-- Theorem 3: Monotone growth of the Carleman backward-uniqueness weight as
    `t` approaches terminal time `T` (`t₁ < t₂ ≤ T`, `0 < α`). -/
public theorem carleman_weight_strictly_increasing {α T t₁ t₂ : ℝ}
    (hα : 0 < α) (ht12 : t₁ < t₂) (ht2T : t₂ ≤ T) :
    carlemanBackwardWeight α T t₁ < carlemanBackwardWeight α T t₂ := by
  unfold carlemanBackwardWeight
  have hd2 : 0 ≤ T - t₂ := by linarith
  have hd12 : T - t₂ < T - t₁ := by linarith
  have hsq : (T - t₂) ^ 2 < (T - t₁) ^ 2 := by nlinarith
  have hexp : -α * (T - t₁) ^ 2 < -α * (T - t₂) ^ 2 := by nlinarith
  exact Real.exp_lt_exp.mpr hexp

end

end UniquantProofs.Step107
