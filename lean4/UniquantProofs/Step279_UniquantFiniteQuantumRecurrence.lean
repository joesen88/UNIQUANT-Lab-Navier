module
public import UniquantProofs.Step278_UniquantReggeSimplicialBianchiIdentity
import Mathlib.Tactic.Linarith
namespace UniquantProofs.Step279
public theorem uniquant_pigeonhole_recurrence {nStates steps : Int} (hstep : nStates + 1 <= steps) : nStates < steps := by linarith
end UniquantProofs.Step279
