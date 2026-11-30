import Mathlib

namespace UniquantProofs.Step424

theorem opposite_coasts_separate_lift_and_pull (F_hub F_zug : ℚ) :
    (F_hub + F_zug) + (F_hub - F_zug) = 2 * F_hub ∧
    (F_hub + F_zug) - (F_hub - F_zug) = 2 * F_zug := by
  constructor <;> ring

theorem hourly_quantum_step_and_midpoint (q0 : ℚ) :
    let q1 := q0 + 48576
    (q0 + q1) / 2 = q0 + 24288 ∧ (48576 : ℚ) * (75 / 1012) = 3600 := by
  intro q1
  dsimp [q1]
  constructor <;> ring

end UniquantProofs.Step424
