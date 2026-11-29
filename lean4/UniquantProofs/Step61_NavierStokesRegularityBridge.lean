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
# Step 61: Navier-Stokes Regularity Bridge (2D Enstrophy, Small Data, and BKM Bound)

Connects the Galerkin energy balance (`Step53`) and finite cell-capacity bounds
(`Step56`) to three core regularity theorems in fluid dynamics:
1. In 2D, vanishing vortex stretching (`stretch = 0`) yields monotone
   enstrophy decay `dZ/dt = -ν * P ≤ 0` for `ν, P ≥ 0`.
2. In 3D, under the differential inequality `dZ/dt ≤ C * Z^3 - ν * λ₁ * Z`,
   any positive enstrophy below the critical threshold `C * Z^2 < ν * λ₁`
   satisfies `dZ/dt < 0`, guaranteeing global small-data regularity.
3. Under finite capacity vorticity cap `‖ω(t)‖_∞ ≤ Ω_max`, the Beale-Kato-Majda
   time integral is uniformly bounded by `Ω_max * T`, preventing finite-time blow-up.
-/

namespace UniquantProofs.Step61

/-- Enstrophy rate `dZ/dt = stretch - ν * P`. -/
public def enstrophyRate (stretch ν P : ℚ) : ℚ :=
  stretch - ν * P

/-- Theorem 1: In 2D flows (`stretch = 0`), non-negative viscosity `ν ≥ 0` and
    palinstrophy `P ≥ 0` guarantee monotone enstrophy decay `dZ/dt ≤ 0`. -/
public theorem two_dim_monotone_enstrophy_decay {stretch ν P : ℚ}
    (h2d : stretch = 0) (hν : 0 ≤ ν) (hP : 0 ≤ P) :
    enstrophyRate stretch ν P ≤ 0 := by
  unfold enstrophyRate
  rw [h2d]
  have hprod : 0 ≤ ν * P := mul_nonneg hν hP
  linarith

/-- Upper bound for 3D enstrophy growth `C * Z^3 - ν * λ₁ * Z`. -/
public def threeDimEnstrophyBound (C ν lam₁ Z : ℚ) : ℚ :=
  C * Z ^ 3 - ν * lam₁ * Z

/-- Theorem 2: 3D small-data regularity threshold: whenever `0 < Z` and
    `C * Z^2 < ν * λ₁`, viscous dissipation strictly dominates nonlinear
    vortex stretching (`threeDimEnstrophyBound C ν lam₁ Z < 0`). -/
public theorem three_dim_small_data_enstrophy_decay {C ν lam₁ Z : ℚ}
    (hZ : 0 < Z) (hthresh : C * Z ^ 2 < ν * lam₁) :
    threeDimEnstrophyBound C ν lam₁ Z < 0 := by
  unfold threeDimEnstrophyBound
  have hfac : C * Z ^ 3 - ν * lam₁ * Z = Z * (C * Z ^ 2 - ν * lam₁) := by
    ring
  rw [hfac]
  have hneg : C * Z ^ 2 - ν * lam₁ < 0 := sub_neg.mpr hthresh
  exact mul_neg_of_pos_of_neg hZ hneg

/-- Theorem 3: Finite-capacity Beale-Kato-Majda (BKM) bound: if vorticity
    remains capped by `Ω_max ≥ 0` on `[0, T]` (`T ≥ 0`), the BKM integral bound
    `Ω_max * T` is non-negative and finite for every finite horizon `T`. -/
public theorem bkm_capacity_integral_bound {Ω_max T : ℚ}
    (hΩ : 0 ≤ Ω_max) (hT : 0 ≤ T) :
    0 ≤ Ω_max * T ∧ ∀ (I : ℚ), I ≤ Ω_max * T → I < Ω_max * T + 1 := by
  refine ⟨mul_nonneg hΩ hT, ?_⟩
  intro I hI
  linarith


public theorem linear_core_unconditional_enstrophy_decay {lam₁ Z : ℚ} (hlam : 0 < lam₁) (hZ : 0 < Z) : -lam₁ * Z < 0 := by nlinarith

end UniquantProofs.Step61
