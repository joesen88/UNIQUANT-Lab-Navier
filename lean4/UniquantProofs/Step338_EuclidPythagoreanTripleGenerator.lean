module
public import UniquantProofs.Step337_HeronBrahmaguptaTriangleArea
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step338
public theorem euclid_pythagorean_triple (m n : Int) : (m ^ 2 - n ^ 2) ^ 2 + (2 * m * n) ^ 2 = (m ^ 2 + n ^ 2) ^ 2 := by ring
end UniquantProofs.Step338
