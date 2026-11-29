module
public import UniquantProofs.Step331_NyquistQuantumSamplingExactness
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step332
public theorem discrete_continuum_flux_consistency (fLeft fCenter fRight : Int) : (fRight - fCenter) + (fCenter - fLeft) = fRight - fLeft := by ring
end UniquantProofs.Step332
