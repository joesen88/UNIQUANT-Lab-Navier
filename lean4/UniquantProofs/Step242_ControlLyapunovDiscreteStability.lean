module
public import UniquantProofs.Step241_PostQuantumLatticeLweInvariance
import Mathlib.Tactic.Linarith
namespace UniquantProofs.Step242
public theorem lyapunov_strict_decay {v0 v1 alpha xSq : Int} (hdec : v1 - v0 <= -alpha * xSq) (ha : 0 < alpha) (hx : 0 < xSq) : v1 < v0 := by nlinarith
end UniquantProofs.Step242
