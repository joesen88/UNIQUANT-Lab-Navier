module
public import UniquantProofs.Step315_DiophantineAndDeterminantCapstone
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step316
public theorem einstein_gr_double_light_deflection {aNewton aGR gm cSqB : Int} (hn : aNewton * cSqB = 2 * gm) (hgr : aGR * cSqB = 4 * gm) : aGR * cSqB = 2 * (aNewton * cSqB) := by rw [hgr, hn]; ring
end UniquantProofs.Step316
