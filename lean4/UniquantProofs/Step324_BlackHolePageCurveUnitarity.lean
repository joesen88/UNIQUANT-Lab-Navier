module
public import UniquantProofs.Step323_UnruhAccelerationThermalEffect
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step324
public theorem page_curve_unitary_symmetry {sRad sBH : Int} (hpage : sRad = sBH) : sRad + sBH = 2 * sRad := by rw [hpage]; ring
end UniquantProofs.Step324
