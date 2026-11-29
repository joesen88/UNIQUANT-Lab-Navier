module
public import UniquantProofs.Step288_FeynmanPathIntegralPhaseCancellation
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step289
public theorem frobenius_char2_even_cross_term (a b : Int) : (a + b) ^ 2 - (a ^ 2 + b ^ 2) = 2 * (a * b) := by ring
end UniquantProofs.Step289
