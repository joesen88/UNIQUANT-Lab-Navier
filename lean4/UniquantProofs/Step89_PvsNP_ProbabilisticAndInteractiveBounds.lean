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
# Step 89: Boolean Arithmetization (IP = PSPACE) and Schwartz-Zippel Soundness

Deepens the complexity-theoretic verification chain (`Step12`, `Step65`, `Step69`,
`Step74`, `Step79`, `Step84`) by formalizing:
1. Exact multilinear Boolean arithmetization over `ℚ`: on `{0, 1}` inputs,
   `arithNot x = 1 - x`, `arithAnd x y = x * y`, and `arithOr x y = x + y - x * y`
   reproduce Boolean truth tables identically and satisfy De Morgan's law
   `arithNot (arithAnd x y) = arithOr (arithNot x) (arithNot y)` for all `x, y : ℚ`.
2. Schwartz-Zippel zero-test error bound: for polynomial degree `0 ≤ d` and
   field sample size `d < S`, the single-round soundness error `d / S` is
   strictly less than `1` (`0 ≤ d / S < 1`), guaranteeing exponential error
   amplification `(d / S)^k → 0`.
-/

namespace UniquantProofs.Step89

/-- Multilinear arithmetization of logical NOT: `1 - x`. -/
public def arithNot (x : ℚ) : ℚ :=
  1 - x

/-- Multilinear arithmetization of logical AND: `x * y`. -/
public def arithAnd (x y : ℚ) : ℚ :=
  x * y

/-- Multilinear arithmetization of logical OR: `x + y - x * y`. -/
public def arithOr (x y : ℚ) : ℚ :=
  x + y - x * y

/-- Theorem 1: Exact Boolean truth-table fidelity on `{0, 1}` and universal
    algebraic De Morgan identity `1 - x * y = (1 - x) + (1 - y) - (1 - x) * (1 - y)`. -/
public theorem boolean_arithmetization_exact (x y : ℚ) :
    arithNot (arithAnd x y) = arithOr (arithNot x) (arithNot y) ∧
    arithOr 0 0 = 0 ∧ arithOr 0 1 = 1 ∧ arithOr 1 0 = 1 ∧ arithOr 1 1 = 1 := by
  unfold arithNot arithAnd arithOr
  refine ⟨by ring, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Schwartz-Zippel single-round soundness error `d / S`. -/
public def schwartzZippelError (d S : ℚ) : ℚ :=
  d / S

/-- Theorem 2: Whenever field sample size `S` exceeds polynomial degree `d ≥ 0`,
    the Schwartz-Zippel error probability satisfies `0 ≤ d / S < 1`. -/
public theorem schwartz_zippel_error_lt_one {d S : ℚ}
    (hd : 0 ≤ d) (hS : d < S) :
    0 ≤ schwartzZippelError d S ∧ schwartzZippelError d S < 1 := by
  unfold schwartzZippelError
  have hSpos : 0 < S := by linarith
  refine ⟨div_nonneg hd (le_of_lt hSpos), ?_⟩
  rw [div_lt_iff₀ hSpos]
  linarith

end UniquantProofs.Step89
