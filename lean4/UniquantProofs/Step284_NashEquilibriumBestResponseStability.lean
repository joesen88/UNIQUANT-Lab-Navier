module
public import UniquantProofs.Step283_ZeroSumGameMinimaxDuality
import Mathlib.Tactic.Linarith
namespace UniquantProofs.Step284
public theorem nash_no_profitable_deviation {uDev uEq : Int} (hnash : uDev <= uEq) : uDev - uEq <= 0 := by linarith
end UniquantProofs.Step284
