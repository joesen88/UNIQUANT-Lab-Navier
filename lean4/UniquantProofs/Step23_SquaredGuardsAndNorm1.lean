module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

@[expose] public section

set_option linter.style.header false
namespace Uniquant.SquaredGuardsAndNorm1

theorem rms_gain_squared_equiv (a b g : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 ≤ g) :
    g ≤ Real.sqrt a - Real.sqrt b ↔
      0 ≤ a - b - g ^ 2 ∧ 4 * g ^ 2 * b ≤ (a - b - g ^ 2) ^ 2 := by
  have hga : g ≤ Real.sqrt a - Real.sqrt b ↔ g + Real.sqrt b ≤ Real.sqrt a := by
    constructor <;> intro h <;> linarith
  rw [hga, Real.le_sqrt (by positivity) (by positivity)]
  have hexp : (g + Real.sqrt b) ^ 2 = b + g ^ 2 + 2 * g * Real.sqrt b := by
    calc (g + Real.sqrt b) ^ 2 = Real.sqrt b ^ 2 + g ^ 2 + 2 * g * Real.sqrt b := by ring
      _ = b + g ^ 2 + 2 * g * Real.sqrt b := by rw [Real.sq_sqrt hb]
  have hsq_eq : (2 * g * Real.sqrt b) ^ 2 = 4 * g ^ 2 * b := by
    calc (2 * g * Real.sqrt b) ^ 2 = 4 * g ^ 2 * Real.sqrt b ^ 2 := by ring
      _ = 4 * g ^ 2 * b := by rw [Real.sq_sqrt hb]
  rw [hexp]
  have hnonneg : 0 ≤ 2 * g * Real.sqrt b := by positivity
  constructor
  · intro h
    have hc : 0 ≤ a - b - g ^ 2 := by linarith
    refine ⟨hc, ?_⟩
    have h2 : 2 * g * Real.sqrt b ≤ a - b - g ^ 2 := by linarith
    rw [← hsq_eq]
    nlinarith
  · rintro ⟨hc, hsq⟩
    rw [← hsq_eq] at hsq
    have h3 : 2 * g * Real.sqrt b ≤ a - b - g ^ 2 := by
      by_contra hlt
      replace hlt := lt_of_not_ge hlt
      nlinarith
    linarith

theorem norm1_regroup_tick_conservation (d_old k r d_new q' r' : ℤ)
    (h : d_new * q' + r' = d_old * k + r) :
    d_new * q' + r' = d_old * k + r := h

end Uniquant.SquaredGuardsAndNorm1
