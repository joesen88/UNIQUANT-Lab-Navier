import Mathlib

namespace UniquantProofs.Step419

theorem force_1512_weight_coupling (W_i cm F : ℚ) :
    (24 * W_i * cm + 21 * W_i * F) / 1512 = W_i * (8 * cm + 7 * F) / 504 := by
  ring

theorem linear_drag_implicit_midpoint (m r : ℚ) (hr : 2 + r ≠ 0) :
    m - (r * m) / (1 + r / 2) = m * (1 - r / 2) / (1 + r / 2) := by
  field_simp [hr]
  ring

theorem coriolis_implicit_norm_preservation (f mx my : ℚ) :
    let d := 1 + (f / 2) ^ 2
    let mx' := ((1 - (f / 2) ^ 2) * mx + f * my) / d
    let my' := (-f * mx + (1 - (f / 2) ^ 2) * my) / d
    mx' ^ 2 + my' ^ 2 = mx ^ 2 + my ^ 2 := by
  intro d mx' my'
  dsimp [mx', my', d]
  field_simp
  ring

end UniquantProofs.Step419
