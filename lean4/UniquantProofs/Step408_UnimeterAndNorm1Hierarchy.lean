import Mathlib

namespace UniquantProofs.Step408

theorem unimeter_to_lq_exact :
    ((13 : ℚ) / 1000) / ((11242217175 : ℚ) / 506) = 3289 / 5621108587500 := by
  norm_num

theorem water_density_exact_mg_per_um3 :
    ((13 : ℚ) / 1000) ^ 3 * 1000 * 1000000 = 2197 := by
  norm_num

theorem liter_to_um3_exact :
    ((1 : ℚ) / 1000) / (((13 : ℚ) / 1000) ^ 3) = 1000000 / 2197 := by
  norm_num

theorem gauge_cm_to_um_exact :
    ((1 : ℚ) / 100) / ((13 : ℚ) / 1000) = 10 / 13 := by
  norm_num

end UniquantProofs.Step408
