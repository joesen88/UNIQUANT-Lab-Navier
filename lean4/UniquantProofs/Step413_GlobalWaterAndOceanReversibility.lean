import Mathlib

namespace UniquantProofs.Step413

theorem global_water_cycle_closed :
    (425000 : ℕ) - 385000 = 40000 ∧ (111000 : ℕ) - 71000 = 40000 := by
  norm_num

theorem ocean_edge_transfer_reversibility (num den Q R_old : ℤ) (hden : den ≠ 0) :
    let T := num * Q + R_old
    den * (T / den) + T % den = num * Q + R_old := by
  intro T
  exact Int.mul_ediv_add_emod T den

theorem coupled_pendulum_hamiltonian_nonneg (W Q A M : ℚ) (hA : 0 < A) (hM : 0 < M) :
    0 ≤ W ^ 2 / (2 * A) + Q ^ 2 / (2 * M) := by
  positivity

end UniquantProofs.Step413
