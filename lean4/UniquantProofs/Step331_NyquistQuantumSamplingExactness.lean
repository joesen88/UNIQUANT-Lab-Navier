module
public import UniquantProofs.Step330_ChaosAndNonlinearDynamicsCapstone
import Mathlib.Tactic.Linarith
namespace UniquantProofs.Step331
public theorem nyquist_quantum_sampling_margin {fMax fSample : Int} (hnyq : 2 * fMax < fSample) : 0 < fSample - 2 * fMax := by linarith
end UniquantProofs.Step331
