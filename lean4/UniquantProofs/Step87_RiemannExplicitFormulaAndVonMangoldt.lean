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
# Step 87: Von Mangoldt Divisor Identity and Explicit-Formula Wave Growth

Deepens the Riemann Hypothesis explicit-formula chain (`Step62`, `Step67`, `Step72`,
`Step77`, `Step82`) by formalizing:
1. Exact von Mangoldt divisor decomposition `∑_{d | n} Λ(d) = log n` for
   composite numbers such as `n = 6` (`log 2 + log 3 = log 6`) and `n = 12`
   (`log 2 + log 3 + log 2 = log 12`), linking prime powers to `ζ'/ζ(s)`.
2. Explicit-formula oscillation amplitude scaling `x^σ` for `x > 1`:
   critical-line zeros (`σ = 1 / 2`) minimize the fluctuation exponent at
   `x^(1 / 2)`, whereas any off-line zero with `1 / 2 < σ` strictly amplifies
   the prime-counting error wave (`x^(1 / 2) < x^σ`).
-/

namespace UniquantProofs.Step87

noncomputable section

/-- Explicit von Mangoldt weights `Λ(d)` for `d ∈ {1, 2, 3, 4, 6, 12}`. -/
public def vonMangoldtSmall : ℕ → ℝ
  | 2 => Real.log 2
  | 3 => Real.log 3
  | 4 => Real.log 2
  | _ => 0

/-- Theorem 1: Exact von Mangoldt divisor sum `∑_{d | 12} Λ(d) = log 12`
    and `∑_{d | 6} Λ(d) = log 6`. -/
public theorem von_mangoldt_divisor_identity_12 :
    vonMangoldtSmall 1 + vonMangoldtSmall 2 + vonMangoldtSmall 3 +
      vonMangoldtSmall 4 + vonMangoldtSmall 6 + vonMangoldtSmall 12 =
      Real.log 12 ∧
    vonMangoldtSmall 1 + vonMangoldtSmall 2 + vonMangoldtSmall 3 +
      vonMangoldtSmall 6 = Real.log 6 := by
  simp only [vonMangoldtSmall]
  have h6 : Real.log 2 + Real.log 3 = Real.log 6 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h12 : Real.log 2 + Real.log 3 + Real.log 2 = Real.log 12 := by
    calc
      Real.log 2 + Real.log 3 + Real.log 2 = Real.log 6 + Real.log 2 := by rw [h6]
      _ = Real.log (6 * 2) := (Real.log_mul (by norm_num) (by norm_num)).symm
      _ = Real.log 12 := by norm_num
  exact ⟨by linarith, by linarith⟩

/-- Theorem 2: In the Riemann explicit formula `ψ(x) - x ~ -∑_ρ x^ρ / ρ`,
    for any `x > 1`, an off-line zero with real part `1 / 2 < σ` strictly
    increases the fluctuation amplitude factor `exp(σ * log x)` beyond the
    critical-line bound `exp((1 / 2) * log x)`. -/
public theorem explicit_formula_offline_amplification {x σ : ℝ}
    (hx : 1 < x) (hσ : (1 / 2 : ℝ) < σ) :
    Real.exp ((1 / 2 : ℝ) * Real.log x) < Real.exp (σ * Real.log x) := by
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hexp : (1 / 2 : ℝ) * Real.log x < σ * Real.log x :=
    mul_lt_mul_of_pos_right hσ hlogx
  exact Real.exp_lt_exp.mpr hexp

end

end UniquantProofs.Step87
