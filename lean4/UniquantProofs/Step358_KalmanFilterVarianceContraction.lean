module
public import UniquantProofs.Step357_PidControllerEquilibriumStability
import Mathlib.Tactic.Linarith
namespace UniquantProofs.Step358
public theorem kalman_posterior_variance_decay {pPrior rNoise : Int} (hp : 0 < pPrior) (hr : 0 < rNoise) : pPrior * rNoise < pPrior * (pPrior + rNoise) := by nlinarith
end UniquantProofs.Step358
