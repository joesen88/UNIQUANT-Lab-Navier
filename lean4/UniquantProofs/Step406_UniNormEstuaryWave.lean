import Mathlib

namespace UniquantProofs.Step406

theorem uni_parts_per_um_exact : (13 : ℕ) * 512 = 6656 := by norm_num

theorem uni_velocity_momentum_identity (N m : ℚ) (hN : N ≠ 0) :
    N * (m / N) = m := by
  field_simp [hN]

theorem uni_wave_transit_remainder (L_um c_um : ℕ) (hc : 0 < c_um) :
    L_um = c_um * (L_um / c_um) + L_um % c_um ∧ L_um % c_um < c_um := by
  exact ⟨(Nat.div_add_mod L_um c_um).symm, Nat.mod_lt L_um hc⟩

theorem uni_coriolis_gauge_linearity (f_q g_um u y_rel : ℚ) (hg : g_um ≠ 0) :
    -(f_q / g_um) * u * y_rel * 6656 = -(6656 * f_q * u * y_rel) / g_um := by
  field_simp [hg]

end UniquantProofs.Step406
