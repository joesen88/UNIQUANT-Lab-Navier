import Mathlib

namespace UniquantProofs.Step429

theorem observer_phase_drift_cancellation (theta1 theta2 w : ℚ) :
    (theta1 + w) - (theta2 + w) = theta1 - theta2 := by
  ring

theorem observer_target_sampled_phase_rate (omega k v_obs v_meas : ℚ) :
    (omega - k * v_obs) - (omega - k * v_meas) = k * (v_meas - v_obs) := by
  ring

theorem clock_rate_zero_apparent_acceleration (s_ddot s_dot f_prime f_ddot : ℚ)
    (hs : s_ddot = 0) (hf : f_ddot = 0) :
    s_ddot / (f_prime ^ 2) - (s_dot * f_ddot) / (f_prime ^ 3) = 0 := by
  rw [hs, hf]
  simp

theorem uniquant_exact_time_addressing (t t0 A : ℚ) :
    let q : ℚ := 75 / 1012
    let rho : ℚ := (t - t0) / q - A
    t0 + q * (A + rho) = t := by
  intro q rho
  dsimp [rho, q]
  ring

end UniquantProofs.Step429
