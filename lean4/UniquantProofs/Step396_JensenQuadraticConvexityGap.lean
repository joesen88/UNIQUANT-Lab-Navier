module
public import UniquantProofs.Step395_SpectralGraphAndDensityCapstone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step396
public theorem jensen_3pt_quadratic_gap (a b c : Int) : 0 <= 3 * (a ^ 2 + b ^ 2 + c ^ 2) - (a + b + c) ^ 2 := by
  have hid : 3 * (a ^ 2 + b ^ 2 + c ^ 2) - (a + b + c) ^ 2 = (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 := by ring
  rw [hid]
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
end UniquantProofs.Step396
