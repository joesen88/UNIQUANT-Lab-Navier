module
public import UniquantProofs.Step280_UniquantGrandResolutionCapstone
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step281
public theorem flux_quantization_step (n phi0 : Int) : (n + 1) * phi0 - n * phi0 = phi0 := by ring
end UniquantProofs.Step281
