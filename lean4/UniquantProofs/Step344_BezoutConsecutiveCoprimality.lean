module
public import UniquantProofs.Step343_GaussTriangularSumInduction
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step344
public theorem bezout_consecutive_coprime (n : Int) : 1 * (n + 1) - 1 * n = 1 := by ring
end UniquantProofs.Step344
