import Mathlib

namespace UniquantProofs.Step416

theorem d3q27_weights_sum_216 :
    1 * 64 + 6 * 16 + 12 * 4 + 8 * 1 = (216 : ℕ) := by
  norm_num

theorem d3q27_axis_product_weights :
    ((1 : ℚ) / 6) * (2 / 3) * (2 / 3) = 16 / 216 ∧
    ((1 : ℚ) / 6) * (1 / 6) * (2 / 3) = 4 / 216 ∧
    ((1 : ℚ) / 6) * (1 / 6) * (1 / 6) = 1 / 216 := by
  norm_num

theorem axis_norm_phase_identity (fp fm : ℚ) (h : fp + fm ≠ 0) :
    (fp + fm) * ((fp - fm) / (fp + fm)) = fp - fm := by
  field_simp [h]

theorem column_kernel_cfl_bound (g h dt dx : ℚ) (hdx : 0 < dx)
    (hcfl : g * h * dt ^ 2 ≤ dx ^ 2) :
    (g * h * dt ^ 2) / dx ^ 2 ≤ 1 := by
  rw [div_le_one (sq_pos_of_pos hdx)]
  exact hcfl

end UniquantProofs.Step416
