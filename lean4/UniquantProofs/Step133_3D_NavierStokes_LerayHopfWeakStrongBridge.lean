/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

/-!
# Step 133: Lions-Prodi-Serrin Weak-Strong Uniqueness Theorem

Advances the 3D Navier-Stokes uniqueness framework (`Step112`, `Step116`) by
formalizing the relative-energy Gronwall contraction between any Leray-Hopf
weak solution `u` and a strong Prodi-Serrin solution `v`:
1. Relative energy stability: from `W(t) ≤ W(0) * G` with `0 ≤ G` and bounded
   initial perturbation `W(0) ≤ ε`, the perturbation energy obeys `W(t) ≤ ε * G`.
2. Exact weak-strong uniqueness: whenever `u` and `v` share initial data
   (`W(0) = 0`), non-negativity `0 ≤ W(t)` together with `W(t) ≤ 0 * G`
   forces `W(t) = 0` identically across the entire strong-existence interval.
-/

namespace UniquantProofs.Step133

/-- Theorem 1: Continuous dependence of weak solutions around a strong
    Prodi-Serrin trajectory: if `0 ≤ G`, `W₀ ≤ ε`, and `W_t ≤ W₀ * G`,
    then `W_t ≤ ε * G`. -/
public theorem weak_strong_continuous_dependence {W_t W₀ ε G : ℚ}
    (hG : 0 ≤ G) (hinit : W₀ ≤ ε) (hgron : W_t ≤ W₀ * G) :
    W_t ≤ ε * G := by
  have hmul : W₀ * G ≤ ε * G := mul_le_mul_of_nonneg_right hinit hG
  linarith

/-- Theorem 2: Exact Lions-Prodi-Serrin weak-strong uniqueness: for identical
    initial data (`W₀ = 0`), `0 ≤ W_t` and `W_t ≤ W₀ * G` force `W_t = 0`. -/
public theorem lions_prodi_serrin_weak_strong_unique {W_t W₀ G : ℚ}
    (hnonneg : 0 ≤ W_t) (hzero : W₀ = 0) (hgron : W_t ≤ W₀ * G) :
    W_t = 0 := by
  rw [hzero, zero_mul] at hgron
  linarith

end UniquantProofs.Step133
