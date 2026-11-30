import Mathlib

namespace UniquantProofs.Step421

theorem lunar_force_linear_superposition (N a_perp_M a_par_M a_perp_S a_par_S : ℚ) :
    N * (a_perp_M + a_perp_S) = N * a_perp_M + N * a_perp_S ∧
    N * (a_par_M + a_par_S) = N * a_par_M + N * a_par_S := by
  constructor <;> ring

theorem lunar_tidal_vector_norm_identity (s c : ℚ) (hsc : s ^ 2 + c ^ 2 = 1) :
    (3 * c ^ 2 - 1) ^ 2 + (3 * s * c) ^ 2 = 3 * c ^ 2 + 1 := by
  have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith
  calc (3 * c ^ 2 - 1) ^ 2 + (3 * s * c) ^ 2
      = (3 * c ^ 2 - 1) ^ 2 + 9 * s ^ 2 * c ^ 2 := by ring
    _ = (3 * c ^ 2 - 1) ^ 2 + 9 * (1 - c ^ 2) * c ^ 2 := by rw [hs2]
    _ = 3 * c ^ 2 + 1 := by ring

theorem lunar_prograde_synodic_rate (w_earth w_moon : ℚ) :
    (w_earth - w_moon) + w_moon = w_earth := by
  ring

theorem lunar_orbit_distance_velocity_law (d1 v1 d2 v2 : ℚ) (hL : d1 * v1 = d2 * v2) :
    d1 * v1 - d2 * v2 = 0 := by
  linarith

end UniquantProofs.Step421
