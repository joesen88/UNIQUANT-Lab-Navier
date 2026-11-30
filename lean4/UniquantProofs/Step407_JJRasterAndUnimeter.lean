import Mathlib

namespace UniquantProofs.Step407

theorem solar_day_and_ut_exact :
    (768 : ℕ) * 1518 = 1165824 ∧ (13 : ℕ) * 4096 = 53248 := by
  norm_num

theorem water_density_and_cm_exact :
    ((13 : ℚ) / 1000) ^ 3 * 1000 * 1000000 = 2197 ∧
    ((1 : ℚ) / 100) / ((13 : ℚ) / 1000) = 10 / 13 := by
  norm_num

theorem spherical_shell_volume_factor (omega r1 r2 : ℚ) :
    omega * (r2 ^ 3 - r1 ^ 3) / 3 =
      omega * (r2 - r1) * (r2 ^ 2 + r2 * r1 + r1 ^ 2) / 3 := by
  ring

end UniquantProofs.Step407
