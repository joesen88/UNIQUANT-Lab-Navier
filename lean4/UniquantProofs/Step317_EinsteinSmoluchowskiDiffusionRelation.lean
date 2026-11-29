module
public import UniquantProofs.Step316_EinsteinGravitationalLensingFactor2
import Mathlib.Tactic.Linarith
namespace UniquantProofs.Step317
public theorem einstein_smoluchowski_positive_diffusion {mu kbT : Int} (hm : 0 < mu) (ht : 0 < kbT) : 0 < mu * kbT := by nlinarith
end UniquantProofs.Step317
