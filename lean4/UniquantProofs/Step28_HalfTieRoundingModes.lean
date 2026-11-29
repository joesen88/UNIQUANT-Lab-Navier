module

public import Mathlib.Tactic

@[expose] public section

set_option linter.style.header false
namespace Uniquant.HalfTieRoundingModes

/-- **Half-tie rounding to even (`NEAREST_EVEN` in `quant_norm_v1.h`)**
Bei `2 * r = d` rundet die Regel `q' = if q % 2 ≠ 0 then q + 1 else q`
deterministisch auf eine gerade Ganzzahl (`q' % 2 = 0`). -/
theorem nearest_even_half_tie_is_even (q : ℤ) :
    (if q % 2 ≠ 0 then q + 1 else q) % 2 = 0 := by
  omega

/-- **Half-tie stagnation guard (`_nearest_toward_zero_tie` in `quant_integer_solver.py`)**
Bei einer Korrektur von exakt `± 1/2` (`2 * r = d` mit `0 ≤ r < d`) gilt
`2 * r > d` ist falsch, sodass `ΔK = 0` gewählt wird und keine Gitteroszillation entsteht. -/
theorem toward_zero_half_tie_zero_step (r d : ℤ) (h : 2 * r = d) :
    ¬ (2 * r > d) := by
  omega

/-- **Exact power-of-two scaling (`rescale` in `quant_normalization.py`)** -/
theorem rescale_pow2_shift_exact (n d : ℚ) (k : ℕ) (hd : d ≠ 0) :
    (n * (2 : ℚ) ^ k) / (d * (2 : ℚ) ^ k) = n / d := by
  have h2 : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  field_simp [hd, h2]

end Uniquant.HalfTieRoundingModes
