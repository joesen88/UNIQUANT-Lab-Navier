module
public import UniquantProofs.Step305_UltraDeepMasterworksCapstone
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step306
public theorem brahmagupta_fibonacci_two_squares (a b c d : Int) : (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 := by ring
end UniquantProofs.Step306
