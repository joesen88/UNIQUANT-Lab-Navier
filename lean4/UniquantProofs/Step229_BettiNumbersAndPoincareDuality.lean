module
public import UniquantProofs.Step228_HodgeLaplacianHarmonicForms
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step229
public theorem poincare_duality_3d_euler_zero {b0 b1 b2 b3 : Int} (hd0 : b0 = b3) (hd1 : b1 = b2) : b0 - b1 + b2 - b3 = 0 := by rw [hd0, hd1]; ring
end UniquantProofs.Step229
