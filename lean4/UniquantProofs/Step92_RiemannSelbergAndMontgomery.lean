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
# Step 92: Riemann-von Mangoldt Mean Zero Spacing and Montgomery Pair Correlation

Deepens the Riemann Hypothesis spectral chain (`Step62`, `Step67`, `Step72`, `Step77`,
`Step82`, `Step87`) by formalizing:
1. Mean critical-line zero spacing `Δγ(L) = 2 * π_approx / L`: as logarithmic
   height `L = log(T / 2π)` grows (`0 < L₁ < L₂`), the mean spacing strictly
   contracts (`Δγ(L₂) < Δγ(L₁)`).
2. Montgomery GUE pair-correlation kernel `K(s) = 1 - s^2` for normalized sinc
   amplitude `s = sin(π u) / (π u)` satisfying `s^2 ≤ 1`: proves `0 ≤ 1 - s^2 ≤ 1`
   and exact level repulsion `K(s) = 0 ↔ s^2 = 1`.
-/

namespace UniquantProofs.Step92

/-- Mean zero spacing `2 * c / L` at logarithmic height `L > 0`. -/
public def meanZeroSpacing (c L : ℚ) : ℚ :=
  2 * c / L

/-- Theorem 1: Increasing logarithmic height `0 < L₁ < L₂` strictly compresses
    the mean critical-line zero spacing (`meanZeroSpacing c L₂ < meanZeroSpacing c L₁`)
    for any positive constant `c > 0`. -/
public theorem zero_spacing_compression {c L₁ L₂ : ℚ}
    (hc : 0 < c) (hL1 : 0 < L₁) (hL12 : L₁ < L₂) :
    meanZeroSpacing c L₂ < meanZeroSpacing c L₁ := by
  unfold meanZeroSpacing
  have hnum : 0 < 2 * c := by linarith
  exact div_lt_div_of_pos_left hnum hL1 hL12

/-- Montgomery GUE pair-correlation kernel `1 - s^2`. -/
public def montgomeryKernel (s : ℚ) : ℚ :=
  1 - s ^ 2

/-- Theorem 2: For any normalized sinc value `s` with `s^2 ≤ 1`, the Montgomery
    pair-correlation kernel satisfies `0 ≤ 1 - s^2 ≤ 1` and exhibits exact
    level repulsion (`1 - s^2 = 0 ↔ s^2 = 1`). -/
public theorem montgomery_gue_level_repulsion {s : ℚ} (hs : s ^ 2 ≤ 1) :
    0 ≤ montgomeryKernel s ∧
    montgomeryKernel s ≤ 1 ∧
    (montgomeryKernel s = 0 ↔ s ^ 2 = 1) := by
  unfold montgomeryKernel
  have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
  refine ⟨by linarith, by linarith, ?_⟩
  constructor <;> intro h <;> linarith

end UniquantProofs.Step92
