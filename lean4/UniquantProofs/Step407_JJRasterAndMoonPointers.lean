import Mathlib

namespace UniquantProofs.Step407

theorem solar_day_quanta_exact : (768 : ℕ) * 1518 = 1165824 := by norm_num

theorem jj_jump_quanta_exact :
    (187 : ℚ) / ((75 : ℚ) / 1012) = 2523 + 19 / 75 := by norm_num

theorem pointer_cycle_remainder (diff_N Z : ℕ) (hZ : 0 < Z) :
    diff_N = Z * (diff_N / Z) + diff_N % Z ∧ diff_N % Z < Z := by
  exact ⟨(Nat.div_add_mod diff_N Z).symm, Nat.mod_lt diff_N hZ⟩

theorem linear_rain_reservoir_balance (S P_in Q_out : ℚ) :
    (S + P_in - Q_out) + Q_out = S + P_in := by
  ring

end UniquantProofs.Step407
