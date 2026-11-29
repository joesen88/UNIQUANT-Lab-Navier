module
public import UniquantProofs.Step347_Cramer2x2LinearSystemExactness
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step348
public theorem chebyshev_t4_exact_expansion (x : Int) : 2 * (2 * x ^ 2 - 1) ^ 2 - 1 = 8 * x ^ 4 - 8 * x ^ 2 + 1 := by ring
end UniquantProofs.Step348
