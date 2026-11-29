module
public import UniquantProofs.Step322_BekensteinUniversalEntropyBound
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step323
public theorem unruh_double_accel_double_temp {kT1 kT2 hbar a1 a2 : Int} (h1 : kT1 = hbar * a1) (h2 : kT2 = hbar * a2) (ha : a2 = 2 * a1) : kT2 = 2 * kT1 := by rw [h2, ha, h1]; ring
end UniquantProofs.Step323
