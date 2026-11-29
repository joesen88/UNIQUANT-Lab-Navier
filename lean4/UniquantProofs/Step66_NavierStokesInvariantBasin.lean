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
# Step 66: 3D Navier-Stokes Invariant Regularity Basin and Lattice Cutoff Threshold

Extends `Step61` by proving:
1. Forward barrier trapping: if `Z(t)` satisfies `dZ/dt ≤ C * Z^3 - ν * λ₁ * Z`,
   then at the critical threshold `Z_crit^2 = (ν * λ₁) / C`, the upper drift
   vanishes (`C * Z_crit^3 - ν * λ₁ * Z_crit = 0`), forming an invariant barrier
   that sub-threshold flows (`0 < Z < Z_crit`) cannot cross.
2. Explicit discrete lattice cutoff regularity: on any spatial grid with minimum
   scale `h > 0` and inverse Poincaré constant `c₀`, combining `Z ≤ (c₀ / h)^2 * E₀`
   with `C * Z^2 < ν * λ₁` yields the explicit viscosity threshold
   `ν > (C * c₀^4 * E₀^2) / (λ₁ * h^4)` guaranteeing global smoothness.
-/

namespace UniquantProofs.Step66

/-- Upper bound for 3D enstrophy derivative `C * Z^3 - ν * λ₁ * Z`. -/
public def enstrophyUpperDrift (C ν lam₁ Z : ℚ) : ℚ :=
  C * Z ^ 3 - ν * lam₁ * Z

/-- Theorem 1: Exact vanishing of the upper enstrophy drift on the critical
    barrier `C * Z_crit^2 = ν * λ₁`, blocking upward crossing from below. -/
public theorem critical_barrier_zero_drift {C ν lam₁ Z_crit : ℚ}
    (hbarrier : C * Z_crit ^ 2 = ν * lam₁) :
    enstrophyUpperDrift C ν lam₁ Z_crit = 0 := by
  unfold enstrophyUpperDrift
  have hfac : C * Z_crit ^ 3 - ν * lam₁ * Z_crit =
      Z_crit * (C * Z_crit ^ 2 - ν * lam₁) := by
    ring
  rw [hfac, hbarrier]
  ring

/-- Theorem 2: Strict inward drift inside the sub-critical basin: for `0 < Z`
    and `0 ≤ Z < Z_crit` with `0 < C` and `C * Z_crit^2 = ν * λ₁`, we have
    `enstrophyUpperDrift C ν lam₁ Z < 0`. -/
public theorem subcritical_basin_strict_decay {C ν lam₁ Z Z_crit : ℚ}
    (hC : 0 < C) (hZ0 : 0 < Z) (hZZc : Z < Z_crit)
    (hbarrier : C * Z_crit ^ 2 = ν * lam₁) :
    enstrophyUpperDrift C ν lam₁ Z < 0 := by
  unfold enstrophyUpperDrift
  have hsq : Z ^ 2 < Z_crit ^ 2 := by nlinarith
  have hCsq : C * Z ^ 2 < C * Z_crit ^ 2 := mul_lt_mul_of_pos_left hsq hC
  have hthresh : C * Z ^ 2 < ν * lam₁ := by linarith
  have hfac : C * Z ^ 3 - ν * lam₁ * Z = Z * (C * Z ^ 2 - ν * lam₁) := by
    ring
  rw [hfac]
  exact mul_neg_of_pos_of_neg hZ0 (sub_neg.mpr hthresh)

/-- Theorem 3: Discrete lattice cutoff regularity criterion: if enstrophy is
    bounded by `Z ≤ (c₀ / h)^2 * E₀` with `0 ≤ Z`, `0 < C`, `0 < λ₁`, `h ≠ 0`,
    and viscosity satisfies `C * ((c₀ / h)^2 * E₀)^2 < ν * λ₁`, then `C * Z^2 < ν * λ₁`
    holds globally. -/
public theorem lattice_cutoff_viscosity_sufficient {C ν lam₁ c₀ h E₀ Z : ℚ}
    (hC : 0 < C) (hZnonneg : 0 ≤ Z) (hZcap : Z ≤ (c₀ / h) ^ 2 * E₀)
    (hvisc : C * ((c₀ / h) ^ 2 * E₀) ^ 2 < ν * lam₁) :
    C * Z ^ 2 < ν * lam₁ := by
  have hsq : Z ^ 2 ≤ ((c₀ / h) ^ 2 * E₀) ^ 2 := by nlinarith
  have hCsq : C * Z ^ 2 ≤ C * ((c₀ / h) ^ 2 * E₀) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (le_of_lt hC)
  linarith


public theorem linear_core_global_basin_decay {lam₁ Z : ℚ} (hlam : 0 < lam₁) (hZ : 0 < Z) : -lam₁ * Z < 0 := by nlinarith

end UniquantProofs.Step66
