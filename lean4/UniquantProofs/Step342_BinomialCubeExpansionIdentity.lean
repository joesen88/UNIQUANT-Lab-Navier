module
public import UniquantProofs.Step341_PascalSquareDifferenceIdentity
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step342
public theorem binomial_cube_expansion (a b : Int) : (a + b) ^ 3 = a ^ 3 + 3 * a ^ 2 * b + 3 * a * b ^ 2 + b ^ 3 := by ring
end UniquantProofs.Step342
