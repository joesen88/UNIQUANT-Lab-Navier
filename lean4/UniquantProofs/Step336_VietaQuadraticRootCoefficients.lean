module
public import UniquantProofs.Step335_UniquantCoreArchitectureCapstone
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step336
public theorem vieta_quadratic_roots (x r1 r2 : Int) : (x - r1) * (x - r2) = x ^ 2 - (r1 + r2) * x + r1 * r2 := by ring
end UniquantProofs.Step336
