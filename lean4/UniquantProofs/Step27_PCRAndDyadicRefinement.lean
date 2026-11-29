module

public import Mathlib.Tactic

@[expose] public section

set_option linter.style.header false
namespace Uniquant.PCRAndDyadicRefinement

theorem dyadic_refinement_preserves_value (K : ℤ) (h : ℝ) :
    ((2 * K : ℤ) : ℝ) * (h / 2) = (K : ℝ) * h := by
  push_cast
  ring

theorem m_matrix_linf_error_bound (d l u e_left e_mid e_right ε : ℝ)
    (hl : l ≤ 0) (hu : u ≤ 0) (hδ : 0 < d + l + u)
    (hmax_l : |e_left| ≤ |e_mid|) (hmax_r : |e_right| ≤ |e_mid|)
    (hres : |l * e_left + d * e_mid + u * e_right| ≤ ε * (d + l + u)) :

    |e_mid| ≤ ε := by
  have hd : 0 < d := by linarith
  have h1 : d * |e_mid| = |d * e_mid| := by rw [abs_mul, abs_of_pos hd]
  have htri : |d * e_mid| ≤ |l * e_left + d * e_mid + u * e_right| + |l * e_left| + |u * e_right| := by
    have eq : d * e_mid = (l * e_left + d * e_mid + u * e_right) - l * e_left - u * e_right := by ring
    calc |d * e_mid|
      _ = |(l * e_left + d * e_mid + u * e_right) - l * e_left - u * e_right| := by rw [eq]
      _ ≤ |(l * e_left + d * e_mid + u * e_right) - l * e_left| + |u * e_right| := abs_sub _ _
      _ ≤ |l * e_left + d * e_mid + u * e_right| + |l * e_left| + |u * e_right| := by
          linarith [abs_sub (l * e_left + d * e_mid + u * e_right) (l * e_left)]
  have hl_abs : |l * e_left| ≤ (-l) * |e_mid| := by
    rw [abs_mul, abs_of_nonpos hl]
    exact mul_le_mul_of_nonneg_left hmax_l (by linarith)
  have hu_abs : |u * e_right| ≤ (-u) * |e_mid| := by
    rw [abs_mul, abs_of_nonpos hu]
    exact mul_le_mul_of_nonneg_left hmax_r (by linarith)
  have hcomb : (d + l + u) * |e_mid| ≤ ε * (d + l + u) := by linarith
  nlinarith

theorem row_scaling_preserves_solution (s l d u x_l x_m x_r b : ℚ) (hs : s ≠ 0) :
    (s * l) * x_l + (s * d) * x_m + (s * u) * x_r = s * b ↔
      l * x_l + d * x_m + u * x_r = b := by
  constructor
  · intro h; apply mul_left_cancel₀ hs; linarith
  · intro h
    calc (s * l) * x_l + (s * d) * x_m + (s * u) * x_r
      _ = s * (l * x_l + d * x_m + u * x_r) := by ring
      _ = s * b := by rw [h]

end Uniquant.PCRAndDyadicRefinement
