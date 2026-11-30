import Mathlib

namespace UniquantProofs.Step415

theorem piston_compression_work_step (E_n beta : ℚ) (hb : 1 + beta ≠ 0) :
    E_n * ((1 - beta) / (1 + beta)) * (1 + beta) = E_n * (1 - beta) := by
  field_simp [hb]

theorem wall_heat_exchange_step (E_n E_W G : ℚ) (hG : 1 + G ≠ 0) :
    (E_n + G * E_W) / (1 + G) - E_W = (E_n - E_W) / (1 + G) := by
  field_simp [hG]
  ring

theorem pump_linear_characteristic (p_drive R_loss Q : ℚ) :
    (p_drive - R_loss * Q) + R_loss * Q = p_drive := by
  ring

theorem richardson_second_order_extrapolation (Q2 Q3 : ℚ) :
    Q3 + (Q3 - Q2) / 3 = (4 * Q3 - Q2) / 3 := by
  ring

end UniquantProofs.Step415
