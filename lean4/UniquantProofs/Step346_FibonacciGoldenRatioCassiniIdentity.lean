module
public import UniquantProofs.Step345_CombinatoricsAndAlgebraFinaleCapstone
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step346
public theorem fibonacci_golden_norm_alternation (fPrev fCurr : Int) : (fCurr + fPrev) ^ 2 - (fCurr + fPrev) * fCurr - fCurr ^ 2 = -(fCurr ^ 2 - fCurr * fPrev - fPrev ^ 2) := by ring
end UniquantProofs.Step346
