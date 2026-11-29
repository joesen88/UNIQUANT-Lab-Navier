module
public import UniquantProofs.Step325_BlackHoleQuantumThermodynamicsCapstone
import Mathlib.Tactic.Linarith
namespace UniquantProofs.Step326
public theorem lorenz_attractor_trapping_decay {vSq rBound sigma : Int} (hs : 0 < sigma) (hex : 0 < vSq - rBound) : vSq - sigma * (vSq - rBound) < vSq := by nlinarith
end UniquantProofs.Step326
