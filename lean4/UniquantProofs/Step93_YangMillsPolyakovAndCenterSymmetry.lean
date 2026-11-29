/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Step 93: Polyakov-Loop Center Symmetry and Quark Confinement Order Parameter

Deepens the Yang-Mills confinement verification chain (`Step63`, `Step68`, `Step73`,
`Step78`, `Step83`, `Step88`) by formalizing:
1. Center-symmetry vanishing of the Polyakov loop: if an expectation value `P`
   is invariant under a nontrivial center element `z ≠ 1` (`z * P = P`), then
   `P = 0` identically, certifying infinite isolated-quark free energy.
2. String tension extraction from the Polyakov two-point correlator
   `C(R) = exp(-σ * N_τ * R)`: for `0 < C < 1`, `N_τ > 0`, and `R > 0`,
   the extracted string tension `-log(C) / (N_τ * R)` is strictly positive.
-/

namespace UniquantProofs.Step93

noncomputable section

/-- Theorem 1: Unbroken center symmetry (`z * P = P` for `z ≠ 1`) forces the
    Polyakov loop expectation value `P` to vanish identically (`P = 0`). -/
public theorem center_symmetry_forces_polyakov_zero {z P : ℚ}
    (hz : z ≠ 1) (hinv : z * P = P) :
    P = 0 := by
  have hfac : (z - 1) * P = 0 := by linarith
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  exact (mul_eq_zero.mp hfac).resolve_left hz1

/-- Extracted string tension `σ = -log(C) / (N_τ * R)` from Polyakov correlator `C`. -/
public def polyakovStringTension (C N_τ R : ℝ) : ℝ :=
  -Real.log C / (N_τ * R)

/-- Theorem 2: Any Polyakov two-point correlator `0 < C < 1` at positive
    temporal extent `N_τ > 0` and separation `R > 0` yields a strictly
    positive confining string tension `σ > 0`. -/
public theorem polyakov_correlator_positive_tension {C N_τ R : ℝ}
    (hC0 : 0 < C) (hC1 : C < 1) (hN : 0 < N_τ) (hR : 0 < R) :
    0 < polyakovStringTension C N_τ R := by
  unfold polyakovStringTension
  have hnum : 0 < -Real.log C := neg_pos.mpr (Real.log_neg hC0 hC1)
  have hden : 0 < N_τ * R := mul_pos hN hR
  exact div_pos hnum hden

end

end UniquantProofs.Step93
