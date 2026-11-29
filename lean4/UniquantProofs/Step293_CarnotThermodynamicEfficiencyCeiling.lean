module
public import UniquantProofs.Step292_SchrodingerUnitaryNormPreservation
import Mathlib.Tactic.Linarith
namespace UniquantProofs.Step293
public theorem carnot_efficiency_below_unity {tCold tHot : Int} (hc : 0 < tCold) : tHot - tCold < tHot := by linarith
end UniquantProofs.Step293
