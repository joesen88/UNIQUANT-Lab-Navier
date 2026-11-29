module
public import UniquantProofs.Step393_QuantumDensityMatrixPurityBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step394
public theorem sylvester_2x2_positive_definite {a b c x y : Int} (ha : 0 < a) (hdet : 0 < a * c - b ^ 2) : 0 <= a * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) := by
  have hsq : a * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) = (a * x + b * y) ^ 2 + (a * c - b ^ 2) * y ^ 2 := by ring
  rw [hsq]
  nlinarith [sq_nonneg (a * x + b * y), sq_nonneg y]
end UniquantProofs.Step394
