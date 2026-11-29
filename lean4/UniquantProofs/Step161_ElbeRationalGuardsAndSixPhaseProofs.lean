/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

namespace UniquantProofs.Step161

open Finset

public theorem rms_gain_at_least_sound {a b g : ℝ}
    (_ha : 0 ≤ a) (hb : 0 ≤ b) (_hg : 0 ≤ g)
    (hc : 0 ≤ a - b - g ^ 2)
    (hsq : 4 * g ^ 2 * b ≤ (a - b - g ^ 2) ^ 2) :
    g ≤ Real.sqrt a - Real.sqrt b := by
  have hsb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
  have hsb_nn : 0 ≤ Real.sqrt b := Real.sqrt_nonneg b
  have hcross : 2 * g * Real.sqrt b ≤ a - b - g ^ 2 := by
    nlinarith [sq_nonneg (a - b - g ^ 2 - 2 * g * Real.sqrt b)]
  have hle : Real.sqrt b + g ≤ Real.sqrt a :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  linarith

public theorem rms_increase_at_most_sound {a b t : ℝ}
    (ha : 0 ≤ a) (_hb : 0 ≤ b) (ht : 0 ≤ t)
    (hguard : b - a - t ^ 2 ≤ 0 ∨ (b - a - t ^ 2) ^ 2 ≤ 4 * t ^ 2 * a) :
    Real.sqrt b - Real.sqrt a ≤ t := by
  have hsa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  have hsa_nn : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
  have hgoal_sq : b ≤ (Real.sqrt a + t) ^ 2 := by
    rcases hguard with hle0 | hsq
    · nlinarith
    · have h2 : (2 * t * Real.sqrt a) ^ 2 = 4 * t ^ 2 * a := by nlinarith
      have hpos : 0 ≤ 2 * t * Real.sqrt a := by positivity
      have hcross : b - a - t ^ 2 ≤ 2 * t * Real.sqrt a := by
        nlinarith [sq_nonneg (2 * t * Real.sqrt a - (b - a - t ^ 2))]
      nlinarith
  have hle : Real.sqrt b ≤ Real.sqrt a + t :=
    (Real.sqrt_le_iff).mpr ⟨by linarith, hgoal_sq⟩
  linarith

public theorem six_phase_partition_exact (m : Fin 6 → ℝ) (e : ℝ)
    (hsum : ∑ p : Fin 6, m p = 1) :
    ∑ p : Fin 6, m p * e = e := by
  rw [← Finset.sum_mul, hsum, one_mul]

end UniquantProofs.Step161
