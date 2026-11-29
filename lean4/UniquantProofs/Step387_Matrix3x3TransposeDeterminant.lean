module
public import UniquantProofs.Step386_FourVariableAmGmInequality
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step387
public theorem det_3x3_transpose_invariant (a b c d e f g h i : Int) : (a * e * i + b * f * g + c * d * h - c * e * g - b * d * i - a * f * h) = (a * e * i + d * h * c + g * b * f - g * e * c - d * b * i - a * h * f) := by ring
end UniquantProofs.Step387
