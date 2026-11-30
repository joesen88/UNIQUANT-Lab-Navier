import Mathlib

namespace UniquantProofs.Step410

theorem goldstein_kac_packet_reconstruction (eta Q Y : ℚ) (hY : Y ≠ 0) :
    ((eta + Q / Y) / 2) + ((eta - Q / Y) / 2) = eta ∧
    Y * (((eta + Q / Y) / 2) - ((eta - Q / Y) / 2)) = Q := by
  constructor <;> (field_simp [hY]; ring)

theorem goldstein_kac_interface_energy (Y1 Y2 : ℚ) (hY : Y1 + Y2 ≠ 0) :
    Y1 * ((Y1 - Y2) / (Y1 + Y2)) ^ 2 + Y2 * (2 * Y1 / (Y1 + Y2)) ^ 2 = Y1 := by
  field_simp [hY]
  ring

theorem three_strip_and_dgm_storage_balance (V_kern V_watt V_vorland V_trapped : ℚ) :
    (V_kern + V_watt + V_vorland) + V_trapped - V_trapped =
      V_kern + V_watt + V_vorland := by
  ring

end UniquantProofs.Step410
