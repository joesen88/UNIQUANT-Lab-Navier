import Mathlib

namespace UniquantProofs.Step417

theorem subface_flat_surface_equilibrium (N_D pD pS : ℚ) :
    N_D * pD - N_D * (pD - pS) = N_D * pS := by
  ring

theorem tidal_p2_legendre_identity (c : ℚ) :
    (3 * c ^ 2 - 1) / 2 = (3 / 2) * c ^ 2 - (1 / 2) := by
  ring

theorem earth_elastic_tidal_factor (eta zeta : ℚ) :
    eta - (69 / 100) * zeta = (100 * eta - 69 * zeta) / 100 := by
  ring

theorem brackish_baroclinic_pressure_diff (g h rho_sea rho_land : ℚ) :
    g * h * rho_sea - g * h * rho_land = g * h * (rho_sea - rho_land) := by
  ring

end UniquantProofs.Step417
