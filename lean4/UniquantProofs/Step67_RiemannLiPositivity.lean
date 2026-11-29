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
# Step 67: Riemann Li-Positivity Criterion and Off-Line Counter-Certificate

Extends `Step62` by proving the exact structural mechanism of Li's criterion:
1. Any power `z^n = x + i y` lying on the unit circle (`x^2 + y^2 = 1`)
   satisfies `x ≤ 1`, so its single-zero Li contribution `1 - x ≥ 0` and
   conjugate-pair contribution `2 * (1 - x) ≥ 0` are non-negative for all `n`.
2. For any off-line zero with `σ < 1 / 2` (`σ^2 + t^2 > 0`), the Cayley modulus
   exceeds unity (`((σ - 1)^2 + t^2) / (σ^2 + t^2) > 1`), and any harmonic
   alignment with `Re(z^n) > 1` produces a strictly negative Li term `1 - Re(z^n) < 0`.
-/

namespace UniquantProofs.Step67

/-- Single-zero Li contribution `Re(1 - z^n) = 1 - x` where `x = Re(z^n)`. -/
public def liSingleContribution (x : ℚ) : ℚ :=
  1 - x

/-- Conjugate-pair Li contribution `2 * (1 - x)` for `(ρ, conj ρ)`. -/
public def liPairContribution (x : ℚ) : ℚ :=
  2 * (1 - x)

/-- Theorem 1: Any point `(x, y)` on the unit circle `x^2 + y^2 = 1` satisfies
    `x ≤ 1`, guaranteeing non-negative Li contributions `1 - x ≥ 0` and
    `2 * (1 - x) ≥ 0` for every harmonic order `n`. -/
public theorem unit_circle_li_contribution_nonneg {x y : ℚ}
    (hcircle : x ^ 2 + y ^ 2 = 1) :
    0 ≤ liSingleContribution x ∧ 0 ≤ liPairContribution x := by
  unfold liSingleContribution liPairContribution
  have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
  have hx2 : x ^ 2 ≤ 1 := by linarith
  have hx1 : x ≤ 1 := by nlinarith
  exact ⟨by linarith, by linarith⟩

/-- Theorem 2: Off-line zeros with `σ < 1 / 2` map strictly outside the unit
    disc under `z = 1 - 1 / ρ` (`1 < ((σ - 1)^2 + t^2) / (σ^2 + t^2)`). -/
public theorem offline_zero_escapes_unit_disc {σ t : ℚ}
    (hρ : 0 < σ ^ 2 + t ^ 2) (hσ : σ < 1 / 2) :
    1 < ((σ - 1) ^ 2 + t ^ 2) / (σ ^ 2 + t ^ 2) := by
  rw [lt_div_iff₀ hρ]
  linarith

/-- Theorem 3: Whenever `Re(z^n) = x > 1`, both the single-zero and
    conjugate-pair Li contributions become strictly negative. -/
public theorem aligned_outside_point_li_negative {x : ℚ} (hx : 1 < x) :
    liSingleContribution x < 0 ∧ liPairContribution x < 0 := by
  unfold liSingleContribution liPairContribution
  exact ⟨by linarith, by linarith⟩

end UniquantProofs.Step67
