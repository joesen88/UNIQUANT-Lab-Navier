import Mathlib

namespace UniquantProofs.Step414

theorem wave_net_power_flux_identity (rho g Y0 ap am : ℚ) :
    rho * g * (ap + am) * (Y0 * (ap - am)) = rho * g * Y0 * (ap ^ 2 - am ^ 2) := by
  ring

theorem wave_dispersion_real_part (kappa mu w c : ℚ) (hc : c ≠ 0)
    (h1 : kappa ^ 2 - mu ^ 2 = (w / c) ^ 2) :
    c ^ 2 * (kappa ^ 2 - mu ^ 2) = w ^ 2 := by
  calc c ^ 2 * (kappa ^ 2 - mu ^ 2) = c ^ 2 * (w / c) ^ 2 := by rw [h1]
    _ = w ^ 2 := by field_simp [hc]

theorem wave_dispersion_imag_part (kappa mu w c r : ℚ) (hc : c ≠ 0) (hw : w ≠ 0)
    (h2 : 2 * kappa * mu = (w / c) ^ 2 * (r / w)) :
    2 * kappa * mu * c ^ 2 = r * w := by
  calc 2 * kappa * mu * c ^ 2 = ((w / c) ^ 2 * (r / w)) * c ^ 2 := by rw [h2]
    _ = r * w := by field_simp [hc, hw]

end UniquantProofs.Step414
