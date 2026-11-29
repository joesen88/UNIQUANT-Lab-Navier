module
public import UniquantProofs.Step388_RayleighRitzEigenvalueBound
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step389
public theorem two_qubit_hadamard_norm_exact (x00 x01 x10 x11 : Int) : (x00 + x01 + x10 + x11) ^ 2 + (x00 - x01 + x10 - x11) ^ 2 + (x00 + x01 - x10 - x11) ^ 2 + (x00 - x01 - x10 + x11) ^ 2 = 4 * (x00 ^ 2 + x01 ^ 2 + x10 ^ 2 + x11 ^ 2) := by ring
end UniquantProofs.Step389
