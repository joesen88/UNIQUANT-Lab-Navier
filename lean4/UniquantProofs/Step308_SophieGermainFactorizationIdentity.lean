module
public import UniquantProofs.Step307_EulerFourSquareQuaternionNorm
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step308
public theorem sophie_germain_factorization (a b : Int) : a ^ 4 + 4 * b ^ 4 = (a ^ 2 + 2 * b ^ 2 + 2 * a * b) * (a ^ 2 + 2 * b ^ 2 - 2 * a * b) := by ring
end UniquantProofs.Step308
