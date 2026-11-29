module
public import UniquantProofs.Step320_EinsteinCompleteLegacyCapstone
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step321
public theorem hawking_double_mass_half_temp {t1 t2 m1 m2 cHawking : Int} (h1 : t1 * m1 = cHawking) (h2 : t2 * m2 = cHawking) (hm : m2 = 2 * m1) : (2 * t2) * m1 = t1 * m1 := by calc (2 * t2) * m1 = t2 * (2 * m1) := by ring
  _ = t2 * m2 := by rw [hm]
  _ = cHawking := h2
  _ = t1 * m1 := h1.symm
end UniquantProofs.Step321
