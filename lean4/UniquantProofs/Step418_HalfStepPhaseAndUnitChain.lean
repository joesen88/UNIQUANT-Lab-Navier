import Mathlib

namespace UniquantProofs.Step418

theorem tick_and_cycle_quanta_exact :
    (23 : ℚ) * (75 / 1012) = 75 / 44 ∧
    (66 : ℕ) * 23 = 1518 ∧
    1518 + 1 = (1519 : ℕ) := by
  norm_num

theorem half_step_midpoint_velocity (N m F : ℚ) (hN : N ≠ 0) :
    ((m / N) + ((m + F) / N)) / 2 = (m + F / 2) / N := by
  field_simp [hN]
  ring

theorem half_step_boundary_phase_midpoint (N0 N1 : ℚ) :
    (N0 + N1) / 2 - N0 = (N1 - N0) / 2 := by
  ring

end UniquantProofs.Step418
