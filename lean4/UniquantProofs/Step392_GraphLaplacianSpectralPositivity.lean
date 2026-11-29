module
public import UniquantProofs.Step391_GaussianIntegerNormMultiplicativity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step392
public theorem graph_laplacian_3node_nonneg (x1 x2 x3 : Int) : 0 <= x1 * (2 * x1 - x2 - x3) + x2 * (2 * x2 - x1 - x3) + x3 * (2 * x3 - x1 - x2) := by
  have hid : x1 * (2 * x1 - x2 - x3) + x2 * (2 * x2 - x1 - x3) + x3 * (2 * x3 - x1 - x2) = (x1 - x2) ^ 2 + (x2 - x3) ^ 2 + (x3 - x1) ^ 2 := by ring
  rw [hid]
  nlinarith [sq_nonneg (x1 - x2), sq_nonneg (x2 - x3), sq_nonneg (x3 - x1)]
end UniquantProofs.Step392
