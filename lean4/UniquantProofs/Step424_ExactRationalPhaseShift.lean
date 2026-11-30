import Mathlib

namespace UniquantProofs.Step424

theorem rational_coast_phase_superposition (A B c s : ℚ) (hcs : c ^ 2 + s ^ 2 = 1) :
    (A * c + B * s) ^ 2 + (-A * s + B * c) ^ 2 = A ^ 2 + B ^ 2 := by
  calc (A * c + B * s) ^ 2 + (-A * s + B * c) ^ 2
      = (A ^ 2 + B ^ 2) * (c ^ 2 + s ^ 2) := by ring
    _ = A ^ 2 + B ^ 2 := by rw [hcs]; ring

theorem half_step_phase_lag_cancellation (F0 F1 : ℚ) :
    (F0 + F1) / 2 - F0 = F1 - (F0 + F1) / 2 := by
  ring

end UniquantProofs.Step424
