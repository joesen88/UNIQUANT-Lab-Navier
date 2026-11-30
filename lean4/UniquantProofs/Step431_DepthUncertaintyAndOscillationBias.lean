import Mathlib

namespace UniquantProofs.Step431

theorem quadratic_depth_uncertainty_law (B w r sigma_w sigma_r : ℚ)
    (hw : w ≠ 0) (hB : B ≠ 0) (hr : r = B / w) (hs : sigma_r = (r ^ 2 / B) * sigma_w) :
    sigma_r / r = sigma_w / w := by
  rw [hs, hr]; field_simp [hw, hB]

theorem reciprocal_parallax_noise_bias_identity (B w eps : ℚ)
    (hw : w ≠ 0) (hwe : w + eps ≠ 0) :
    B / (w + eps) - B / w = -(B * eps) / (w * (w + eps)) := by
  have hprod : w * (w + eps) ≠ 0 := mul_ne_zero hw hwe
  field_simp [hw, hwe, hprod]; ring

theorem slow_oscillation_quadratic_degeneracy (A c s Omega t : ℚ) :
    let w_quad := A * c - A * Omega * s * t - (1 / 2) * A * Omega ^ 2 * c * t ^ 2
    (w_quad - (A * c - A * Omega * s * t)) / (t ^ 2) = -(1 / 2) * A * Omega ^ 2 * c ∨ t = 0 := by
  intro w_quad
  by_cases ht : t = 0
  · exact Or.inr ht
  · left; dsimp [w_quad]; field_simp [ht]; ring

end UniquantProofs.Step431
