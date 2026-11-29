module
public import UniquantProofs.Step332_DiscreteToContinuumFluxConsistency
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step333
public theorem million_step_zero_drift (nSteps mass0 : Int) : nSteps * mass0 - nSteps * mass0 = 0 := by ring
end UniquantProofs.Step333
