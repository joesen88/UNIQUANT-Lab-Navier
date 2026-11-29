module
public import UniquantProofs.Step342_BinomialCubeExpansionIdentity
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step343
public theorem gauss_sum_induction_step (n : Int) : n * (n + 1) + 2 * (n + 1) = (n + 1) * (n + 2) := by ring
end UniquantProofs.Step343
