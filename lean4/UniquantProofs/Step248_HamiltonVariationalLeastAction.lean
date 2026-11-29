module
public import UniquantProofs.Step247_FinancialClearingZeroDriftInvariance
import Mathlib.Tactic.Linarith
namespace UniquantProofs.Step248
public theorem hamilton_least_action_free_particle {x0 x1 x2 h : Int} (hgeod : 2 * x1 = x0 + x2) : (x1 - x0) ^ 2 + (x2 - x1) ^ 2 <= ((x1 + h) - x0) ^ 2 + (x2 - (x1 + h)) ^ 2 := by
  have hsq : 0 <= 2 * h ^ 2 := by positivity
  have hid : ((x1 + h) - x0) ^ 2 + (x2 - (x1 + h)) ^ 2 - ((x1 - x0) ^ 2 + (x2 - x1) ^ 2) = 2 * h * (2 * x1 - x0 - x2) + 2 * h ^ 2 := by ring
  rw [hgeod] at hid; linarith
end UniquantProofs.Step248
