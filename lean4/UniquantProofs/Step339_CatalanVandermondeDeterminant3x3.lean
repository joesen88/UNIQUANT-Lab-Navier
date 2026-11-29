module
public import UniquantProofs.Step338_EuclidPythagoreanTripleGenerator
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step339
public theorem vandermonde_3x3_determinant (x y z : Int) : (y - x) * (z - x) * (z - y) = (x * y ^ 2 + y * z ^ 2 + z * x ^ 2) - (x ^ 2 * y + y ^ 2 * z + z ^ 2 * x) := by ring
end UniquantProofs.Step339
