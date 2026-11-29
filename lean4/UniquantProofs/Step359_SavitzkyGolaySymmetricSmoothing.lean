module
public import UniquantProofs.Step358_KalmanFilterVarianceContraction
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step359
public theorem savitzky_golay_5pt_linear_exact (a d : Int) : -3 * (a - 2 * d) + 12 * (a - d) + 17 * a + 12 * (a + d) - 3 * (a + 2 * d) = 35 * a := by ring
end UniquantProofs.Step359
