module
public import UniquantProofs.Step397_ChebyshevVarianceTailInequality
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step398
public theorem so4_quaternion_rotation_norm (a b c d x1 x2 x3 x4 : Int) : (a * x1 - b * x2 - c * x3 - d * x4) ^ 2 + (a * x2 + b * x1 + c * x4 - d * x3) ^ 2 + (a * x3 - b * x4 + c * x1 + d * x2) ^ 2 + (a * x4 + b * x3 - c * x2 + d * x1) ^ 2 = (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) := by ring
end UniquantProofs.Step398
