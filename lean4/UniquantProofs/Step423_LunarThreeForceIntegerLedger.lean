import Mathlib

namespace UniquantProofs.Step423

theorem lunar_three_force_ledger_invariant (dt_num dt_den a_hub s_hub a_zug s_zug a_bahn s_bahn R_old : ℤ) :
    let teiler := dt_den * (2 ^ 40)
    let T := dt_num * (a_hub * s_hub + a_zug * s_zug + a_bahn * s_bahn) + R_old
    teiler * (T / teiler) + T % teiler = T := by
  intro teiler T
  exact Int.mul_ediv_add_emod T teiler

theorem lunar_impulse_updates_1512_momentum (W N m F_lunar : ℤ) :
    W * (8 * N + 8 * (m + F_lunar)) + W * (8 * N - 8 * (m + F_lunar)) = 16 * W * N := by
  ring

end UniquantProofs.Step423
