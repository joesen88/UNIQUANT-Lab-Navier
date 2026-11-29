module
public import UniquantProofs.Step257_EinsteinGravitationalRedshift
import Mathlib.Tactic.LinearCombination
namespace UniquantProofs.Step258
public theorem schwarzschild_double_mass_horizon {rs1 rs2 cSq gm1 gm2 : Int} (h1 : rs1 * cSq = 2 * gm1) (h2 : rs2 * cSq = 2 * gm2) (hm : gm2 = 2 * gm1) : rs2 * cSq = 2 * (rs1 * cSq) := by linear_combination h2 + 2 * hm - 2 * h1
end UniquantProofs.Step258
