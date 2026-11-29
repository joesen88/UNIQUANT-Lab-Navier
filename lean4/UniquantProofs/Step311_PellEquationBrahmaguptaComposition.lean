module
public import UniquantProofs.Step310_PureNumberTheoryGemsCapstone
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step311
public theorem pell_brahmagupta_composition (d x1 y1 x2 y2 : Int) : (x1 ^ 2 - d * y1 ^ 2) * (x2 ^ 2 - d * y2 ^ 2) = (x1 * x2 + d * y1 * y2) ^ 2 - d * (x1 * y2 + y1 * x2) ^ 2 := by ring
end UniquantProofs.Step311
