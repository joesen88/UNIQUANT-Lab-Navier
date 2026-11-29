module
public import UniquantProofs.Step312_PellD61GiantFundamentalCertificate
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step313
public theorem fibonacci_cassini_matrix_det (f0 f1 : Int) : f1 * (f0 + 2 * f1) - (f0 + f1) ^ 2 = -(f0 * (f0 + f1) - f1 ^ 2) := by ring
end UniquantProofs.Step313
