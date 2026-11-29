module

public import Mathlib.Tactic

@[expose] public section

set_option linter.style.header false
namespace Uniquant.V5KernelAndCalibration

/-- **V5 Kernel Theorem 1: Contraction safety margin (`MARGIN_NUM / 2^23 < 1`)**
In `elbe_v5_core.h` gilt `MARGIN_NUM = 8388600` und `MARGIN_SHIFT = 23`.
Damit ist der Sicherheitsfaktor strikt kleiner als `1` und nicht-negativ,
sodass donor-begrenzte Abflüsse niemals zu negativen Zellvolumina führen. -/
theorem v5_margin_strictly_below_one :
    (0 : ℚ) < (8388600 : ℚ) / (2 ^ 23 : ℚ) ∧
    (8388600 : ℚ) / (2 ^ 23 : ℚ) < 1 := by
  norm_num

/-- **V5 Kernel Theorem 2: Uniqueness of canonical volume bracketing (`invert_volume`)**
Ist `poly(k) = a * k² + bp * k` mit `a ≥ 0` und `bp > 0` streng monoton für `k ≥ 0`,
dann gibt es zu jedem Zielvolumen `c` höchstens ein `k ≥ 0` mit
`poly(k) ≤ c < poly(k + 1)` — völlig unabhängig von der Newton-Startschätzung. -/
theorem canonical_bracket_unique (a bp : ℤ) (_ha : 0 ≤ a) (_hbp : 0 < bp)
    (k₁ k₂ c : ℤ) (_hk₁ : 0 ≤ k₁) (_hk₂ : 0 ≤ k₂)
    (h1_lo : a * k₁ ^ 2 + bp * k₁ ≤ c) (h1_hi : c < a * (k₁ + 1) ^ 2 + bp * (k₁ + 1))
    (h2_lo : a * k₂ ^ 2 + bp * k₂ ≤ c) (h2_hi : c < a * (k₂ + 1) ^ 2 + bp * (k₂ + 1)) :
    k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hk : k₁ + 1 ≤ k₂ := by omega
    have hmono : a * (k₁ + 1) ^ 2 + bp * (k₁ + 1) ≤ a * k₂ ^ 2 + bp * k₂ := by nlinarith
    linarith
  · have hk : k₂ + 1 ≤ k₁ := by omega
    have hmono : a * (k₂ + 1) ^ 2 + bp * (k₂ + 1) ≤ a * k₁ ^ 2 + bp * k₁ := by nlinarith
    linarith

/-- **Calibrate Before You Decipher: Posterior bounds (`Table 4`)**
Bei Gleichverteilung über `10` Hypothesen (`H0 .. H9`) und `6` widersprechenden
Tests pro Alternative mit Gewicht `ε ∈ [0, 1]` liegt das Verhältnis
`1 / (1 + 9 * ε^6)` stets im Intervall `[1/10, 1]`. -/
theorem posterior_bounds_ten_hypotheses (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    (1 : ℝ) / 10 ≤ 1 / (1 + 9 * ε ^ 6) ∧ 1 / (1 + 9 * ε ^ 6) ≤ 1 := by
  have hpow0 : 0 ≤ ε ^ 6 := pow_nonneg h0 6
  have hpow1 : ε ^ 6 ≤ 1 := pow_le_one₀ h0 h1
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  · rw [div_le_one (by linarith)]
    linarith

end Uniquant.V5KernelAndCalibration
