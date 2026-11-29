module
public import UniquantProofs.Step321_HawkingRadiationInverseMass
import Mathlib.Tactic.Linarith
namespace UniquantProofs.Step322
public theorem bekenstein_entropy_ceiling {sEntropy twoPiRE : Int} (hb : sEntropy <= twoPiRE) : sEntropy - twoPiRE <= 0 := by linarith
end UniquantProofs.Step322
