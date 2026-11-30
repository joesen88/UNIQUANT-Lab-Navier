import Mathlib

namespace UniquantProofs.Step409

theorem ledger_1512_step_invariant (z : ℕ) :
    1512 * (z / 1512) + z % 1512 = z ∧ z % 1512 < 1512 := by
  omega

theorem elbe_twelve_steps_cycle_exact :
    (12 : ℚ) * ((253 : ℚ) / 2) = 1518 := by
  norm_num

end UniquantProofs.Step409
