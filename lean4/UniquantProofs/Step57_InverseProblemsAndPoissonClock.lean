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
# Step 57: Central-Difference Noise Amplification and GLS Scaling

Formalizes the statistical estimation guarantees from *Is Acceleration
Quadratic?* (Section 8) and *Zeit-Raum-Zerlegung* (Section 7):
1. For the second-order central difference operator `â_i = (r_{i+1} - 2 r_i + r_{i-1}) / h²`,
   the sum of squared stencil weights equals `1² + (-2)² + 1² = 6`, yielding
   exact estimator variance `6 * σ_r² / h⁴`.
2. Halving the sampling step `h ↦ h / 2` amplifies second-derivative noise
   variance by a factor of `16`.
3. Under isotropic noise covariance `Σ = σ² I`, Generalized Least Squares
   `(Xᵀ (σ² I)⁻¹ X)⁻¹ Xᵀ (σ² I)⁻¹ y` cancels `σ²` identically to Ordinary
   Least Squares `(Xᵀ X)⁻¹ Xᵀ y`.
-/

namespace UniquantProofs.Step57

/-- Variance of the second-order central-difference acceleration estimator
    `â_i = (r_{i+1} - 2 r_i + r_{i-1}) / h²` for independent variance `σSq`. -/
public def centralDiffAccelVar (σSq h : ℚ) : ℚ :=
  ((1 : ℚ) ^ 2 + (-2 : ℚ) ^ 2 + (1 : ℚ) ^ 2) * σSq / h ^ 4

/-- Theorem 1: Stencil weight sum equals `6` and `Var(â_i) = 6 * σ_r² / h⁴`. -/
public theorem central_diff_variance_exact (σSq h : ℚ) :
    centralDiffAccelVar σSq h = 6 * σSq / h ^ 4 := by
  unfold centralDiffAccelVar
  ring

/-- Theorem 2: Halving the time step `h ↦ h / 2` increases acceleration
    noise variance by a factor of `16`. -/
public theorem halving_step_amplifies_variance_16x {σSq h : ℚ} (hh : h ≠ 0) :
    centralDiffAccelVar σSq (h / 2) = 16 * centralDiffAccelVar σSq h := by
  unfold centralDiffAccelVar
  field_simp [hh]
  ring

/-- Scalar GLS estimator `(xtx / σSq)⁻¹ * (xty / σSq)` under isotropic noise `σSq`. -/
public def isotropicGLS (xtx xty σSq : ℚ) : ℚ :=
  (xtx / σSq)⁻¹ * (xty / σSq)

/-- Theorem 3: Under isotropic covariance `σ² > 0`, `σ²` cancels identically
    so GLS reduces to OLS `xtx⁻¹ * xty`. -/
public theorem isotropic_gls_eq_ols {xtx xty σSq : ℚ} (hσ : σSq ≠ 0) :
    isotropicGLS xtx xty σSq = xtx⁻¹ * xty := by
  unfold isotropicGLS
  field_simp [hσ]

/-- Theorem 4: For `σ_r² > 0` and `h ≠ 0`, halving the sampling step strictly
    worsens acceleration variance (`Var(h / 2) > Var(h)`). -/
public theorem finer_grid_worsens_raw_accel_noise {σSq h : ℚ}
    (hσ : 0 < σSq) (hh : h ≠ 0) :
    centralDiffAccelVar σSq h < centralDiffAccelVar σSq (h / 2) := by
  rw [halving_step_amplifies_variance_16x hh, central_diff_variance_exact]
  have hh4 : 0 < h ^ 4 := by positivity
  have hv : 0 < 6 * σSq / h ^ 4 := div_pos (by linarith) hh4
  linarith

end UniquantProofs.Step57
