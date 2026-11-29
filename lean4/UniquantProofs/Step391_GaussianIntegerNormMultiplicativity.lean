module
public import UniquantProofs.Step390_QuantumSpectralDeepCapstone
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step391
public theorem gaussian_integer_norm_mul (a b c d : Int) : ((a * c - b * d) ^ 2 + (a * d + b * c) ^ 2) = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by ring
end UniquantProofs.Step391
