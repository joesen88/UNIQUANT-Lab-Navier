import Mathlib

namespace UniquantProofs.Step412

theorem central_gravity_inverse_square (GM r : ℚ) (hr : r ≠ 0) :
    (GM / r ^ 2) * r ^ 2 = GM := by
  field_simp [hr]

theorem spherical_shell_hydrostatic_balance (N_in a : ℚ) (ha : 2 + 3 * a ≠ 0) :
    N_in * ((2 - 3 * a) / (2 + 3 * a)) * (2 + 3 * a) = N_in * (2 - 3 * a) := by
  field_simp [ha]

theorem converging_column_area_contraction (A0 r z : ℚ) (hr : r ≠ 0) :
    A0 * ((r - z) / r) ^ 2 = A0 * (1 - 2 * z / r + (z / r) ^ 2) := by
  field_simp [hr]
  ring

theorem spherical_shell_frustum_volume (omega r1 r2 : ℚ) :
    omega * (r2 ^ 3 - r1 ^ 3) / 3 =
      omega * (r2 - r1) * (r2 ^ 2 + r2 * r1 + r1 ^ 2) / 3 := by
  ring

end UniquantProofs.Step412
