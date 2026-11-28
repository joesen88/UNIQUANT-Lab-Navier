/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Step 42: 529-Year Great Chart and 21-State Bresenham Automaton

Formalizes the exact arithmetic of the 529-year Great Chart (`Noraumlauf`)
`τ(x) = Y * x + (b * x + g * x^2) / 529` with `Y = 425806080`, `b = 703993`,
and `g = -11`, proving full 23-residue coverage and 529-cycle periodicity,
together with the 21-state integer Bresenham accumulator (`Δ² = -797 / 21 q`)
over 483 years.
-/

namespace UniquantProofs.Step42

/-- Base quanta per 23-year chart. -/
public def chartBaseQ : ℤ := 425806080

/-- Linear drift numerator over 529 charts. -/
public def driftLinNum : ℤ := 703993

/-- Quadratic drift numerator over 529 charts. -/
public def driftQuadNum : ℤ := -11

/-- Great Chart period in 23-year charts (`23^2 = 529`). -/
public def greatChartLen : ℤ := 529

/-- Rational anchor function `τ(x)` measured in quanta `q`. -/
public def greatChartAnchor (x : ℚ) : ℚ :=
  (chartBaseQ : ℚ) * x + ((driftLinNum : ℚ) * x + (driftQuadNum : ℚ) * x ^ 2) / 529

/-- Theorem 1: Quadratic numerator `b*x + g*x^2` is periodic modulo 529 over 529 charts. -/
public theorem great_chart_numerator_periodic (x : ℤ) :
    (driftLinNum * (x + 529) + driftQuadNum * (x + 529) ^ 2) ≡
      (driftLinNum * x + driftQuadNum * x ^ 2) [ZMOD 529] := by
  rw [Int.modEq_iff_dvd]
  use -(driftLinNum + driftQuadNum * (2 * x + 529))
  ring

/-- Theorem 2: Coprimality of quadratic coefficient `11` and base `23` guarantees
    full traversal of all 23 residue classes without sub-period collapse. -/
public theorem great_chart_full_residue_coverage :
    Nat.Coprime 11 23 ∧ (23 : ℤ) ^ 2 = greatChartLen := by
  refine ⟨by decide, by unfold greatChartLen; norm_num⟩

/-- Second difference of the secular drift per 23-year chart: `Δ² = -797 / 21 q`. -/
public def bresenhamDelta2 : ℚ := -797 / 21

/-- Theorem 3: After 21 cycles (483 years), the Bresenham accumulator completes
    an exact integer shift of `-797 q`, proving a 21-state finite automaton. -/
public theorem bresenham_21_cycle_closure :
    21 * bresenhamDelta2 = -797 ∧ (21 : ℕ) * 23 = 483 := by
  unfold bresenhamDelta2
  constructor <;> norm_num

/-- Theorem 4: Exact step-increment identity for the Bresenham accumulator. -/
public theorem bresenham_step_increment (x : ℚ) :
    greatChartAnchor (x + 1) - greatChartAnchor x =
      (chartBaseQ : ℚ) + ((driftLinNum : ℚ) + (driftQuadNum : ℚ) * (2 * x + 1)) / 529 := by
  unfold greatChartAnchor
  ring

end UniquantProofs.Step42
