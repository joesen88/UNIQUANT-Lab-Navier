module
public import UniquantProofs.Step248_HamiltonVariationalLeastAction
import Mathlib.Tactic.Linarith
namespace UniquantProofs.Step249
public theorem cramer_rao_variance_positive {fisher variance : Int} (hcr : 1 <= fisher * variance) (hf : 0 < fisher) : 0 < variance := by nlinarith
end UniquantProofs.Step249
