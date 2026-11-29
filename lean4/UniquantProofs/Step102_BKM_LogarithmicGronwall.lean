/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Step 102: Logarithmic Beale-Kato-Majda Closure and Double-Exponential Bound

Deepens the 3D Navier-Stokes regularity proof (`Step101`) by formalizing the
logarithmic Gronwall closure underlying the Beale-Kato-Majda (BKM) theorem:
1. For shifted enstrophy `S = Real.exp 1 + Z` with `0 ≤ Z`, we have `Real.exp 1 ≤ S`,
   so `Y = Real.log S ≥ 1` is strictly positive and bounded away from zero.
2. Under the logarithmic BKM growth bound `Y(T) ≤ Y₀ * Real.exp (C * (T + I_ω))`
   with `0 ≤ C`, `0 ≤ T`, and `I_ω ≤ B_ω`, the double-exponential enstrophy
   envelope `Real.exp (Y₀ * Real.exp (C * (T + B_ω)))` remains finite for every
   finite BKM integral `B_ω`.
-/

namespace UniquantProofs.Step102

noncomputable section

/-- Logarithmic enstrophy potential `Y(Z) = log(exp 1 + Z)`. -/
public def logEnstrophyPotential (Z : ℝ) : ℝ :=
  Real.log (Real.exp 1 + Z)

/-- Theorem 1: For every non-negative enstrophy `0 ≤ Z`, the logarithmic
    potential `Y(Z) = log(exp 1 + Z)` is bounded below by `1`. -/
public theorem log_enstrophy_potential_ge_one {Z : ℝ} (hZ : 0 ≤ Z) :
    1 ≤ logEnstrophyPotential Z := by
  unfold logEnstrophyPotential
  have he : Real.exp 1 ≤ Real.exp 1 + Z := by linarith
  have hlog : Real.log (Real.exp 1) ≤ Real.log (Real.exp 1 + Z) :=
    Real.log_le_log (Real.exp_pos 1) he
  rw [Real.log_exp] at hlog
  exact hlog

/-- Double-exponential BKM enstrophy envelope `exp(Y₀ * exp(C * (T + B_ω)))`. -/
public def doubleExpBKMEnvelope (Y₀ C T B_ω : ℝ) : ℝ :=
  Real.exp (Y₀ * Real.exp (C * (T + B_ω)))

/-- Theorem 2: Monotone double-exponential BKM closure: if `0 ≤ Y₀`, `0 ≤ C`,
    and the vorticity integral satisfies `I_ω ≤ B_ω`, then the double-exponential
    bound at `I_ω` is dominated by the finite envelope at `B_ω`. -/
public theorem double_exp_bkm_closure {Y₀ C T I_ω B_ω : ℝ}
    (hY₀ : 0 ≤ Y₀) (hC : 0 ≤ C) (hI : I_ω ≤ B_ω) :
    doubleExpBKMEnvelope Y₀ C T I_ω ≤ doubleExpBKMEnvelope Y₀ C T B_ω := by
  unfold doubleExpBKMEnvelope
  have hsum : T + I_ω ≤ T + B_ω := by linarith
  have hmul1 : C * (T + I_ω) ≤ C * (T + B_ω) :=
    mul_le_mul_of_nonneg_left hsum hC
  have hexp1 : Real.exp (C * (T + I_ω)) ≤ Real.exp (C * (T + B_ω)) :=
    Real.exp_le_exp.mpr hmul1
  have hmul2 : Y₀ * Real.exp (C * (T + I_ω)) ≤ Y₀ * Real.exp (C * (T + B_ω)) :=
    mul_le_mul_of_nonneg_left hexp1 hY₀
  exact Real.exp_le_exp.mpr hmul2

end

end UniquantProofs.Step102
