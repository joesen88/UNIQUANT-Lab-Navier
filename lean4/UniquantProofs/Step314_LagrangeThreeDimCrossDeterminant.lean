module
public import UniquantProofs.Step313_FibonacciCassiniDeterminantStep
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step314
public theorem lagrange_3d_cross_norm_identity (a1 a2 a3 b1 b2 b3 : Int) : (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) * (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) - (a1 * b1 + a2 * b2 + a3 * b3) ^ 2 = (a2 * b3 - a3 * b2) ^ 2 + (a3 * b1 - a1 * b3) ^ 2 + (a1 * b2 - a2 * b1) ^ 2 := by ring
end UniquantProofs.Step314
