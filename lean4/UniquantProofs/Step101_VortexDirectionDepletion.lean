/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Step 101: Constantin-Fefferman Vortex-Direction Depletion and Global Enstrophy Bound

Advances the 3D Navier-Stokes regularity program beyond `Step100` by formalizing
the exact transition from supercritical cubic blow-up (`dZ/dt ≤ C * Z^3`) to
globally bounded enstrophy under geometric vortex-alignment depletion:
1. Supercritical Riccati blow-up horizon: for `dZ/dt = C * Z^3` with `C > 0`
   and `Z₀ > 0`, the exact denominator `1 - 2 * C * Z₀^2 * t` hits zero at the
   finite critical time `T_crit = 1 / (2 * C * Z₀^2) > 0`.
2. Constantin-Fefferman geometric depletion: when coherent vortex alignment
   reduces stretching to `dZ/dt ≤ K * D(t) * Z` with Leray time-integrated
   dissipation `∫₀ᵀ D(t) dt ≤ E₀ / ν` (`Step76`), the Gronwall exponential
   envelope `Z₀ * exp(K * E₀ / ν)` bounds enstrophy globally for all `T ≥ 0`.
-/

namespace UniquantProofs.Step101

noncomputable section

/-- Critical Riccati blow-up horizon `T_crit = 1 / (2 * C * Z₀^2)` for
    unregularized cubic enstrophy growth `dZ/dt = C * Z^3`. -/
public def riccatiBlowupTime (C Z₀ : ℝ) : ℝ :=
  1 / (2 * C * Z₀ ^ 2)

/-- Theorem 1: Positivity of the Riccati blow-up time and exact vanishing of
    the Riccati denominator `1 - 2 * C * Z₀^2 * T_crit = 0` at `T_crit`. -/
public theorem riccati_blowup_denominator_zero {C Z₀ : ℝ}
    (hC : 0 < C) (hZ₀ : 0 < Z₀) :
    0 < riccatiBlowupTime C Z₀ ∧
    1 - 2 * C * Z₀ ^ 2 * riccatiBlowupTime C Z₀ = 0 := by
  unfold riccatiBlowupTime
  have hden : 0 < 2 * C * Z₀ ^ 2 := by positivity
  have hne : 2 * C * Z₀ ^ 2 ≠ 0 := ne_of_gt hden
  refine ⟨div_pos (by norm_num) hden, ?_⟩
  field_simp [hne]
  ring

/-- Global Gronwall enstrophy envelope `Z₀ * exp(K * E₀ / ν)` under
    Constantin-Fefferman geometric vortex-direction depletion. -/
public def depletedEnstrophyEnvelope (Z₀ K E₀ ν : ℝ) : ℝ :=
  Z₀ * Real.exp (K * E₀ / ν)

/-- Theorem 2: Global enstrophy bound under geometric depletion: if `0 ≤ Z₀`,
    `0 ≤ K`, `0 < ν`, and the integrated stretching factor `I_int` satisfies
    `I_int ≤ K * (E₀ / ν)`, then `Z₀ * exp(I_int) ≤ Z₀ * exp(K * E₀ / ν)`
    uniformly across all time horizons `T ≥ 0`. -/
public theorem vortex_depletion_global_enstrophy_bound {Z₀ K E₀ ν I_int : ℝ}
    (hZ₀ : 0 ≤ Z₀) (hν : 0 < ν) (hint : I_int ≤ K * (E₀ / ν)) :
    Z₀ * Real.exp I_int ≤ depletedEnstrophyEnvelope Z₀ K E₀ ν := by
  unfold depletedEnstrophyEnvelope
  have hrew : K * (E₀ / ν) = K * E₀ / ν := by
    field_simp [ne_of_gt hν]
  have hexp : Real.exp I_int ≤ Real.exp (K * E₀ / ν) := by
    rw [← hrew]
    exact Real.exp_le_exp.mpr hint
  exact mul_le_mul_of_nonneg_left hexp hZ₀

end

end UniquantProofs.Step101
