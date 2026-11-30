import Mathlib

namespace UniquantProofs.Step408

theorem two_rate_wall_magic_number :
    ((1 : ℚ) / 1 - 1 / 2) * ((1 : ℚ) / (8 / 7) - 1 / 2) = 3 / 16 := by
  norm_num

theorem integer_teilkante_near_conservation (g_in g_opp p q : ℤ) (hq : 2 * q ≠ 0) :
    let z := (g_in + (2 * q - 1) * g_opp) / (2 * q)
    z + (g_in - z) = g_in := by
  intro z
  ring

theorem integer_teilkante_far_conservation (g_in g_nb p q : ℤ) (hq : q ≠ 0) :
    let z := (2 * p * g_in + (q - 2 * p) * g_nb) / q
    z + (g_in - z) = g_in := by
  intro z
  ring

end UniquantProofs.Step408
