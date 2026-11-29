module
public import UniquantProofs.Step291_DiracSpinorCliffordAnticommutator
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step292
public theorem schrodinger_unitary_norm_conservation {c s : Int} (hunit : c ^ 2 + s ^ 2 = 1) (re im : Int) : (c * re - s * im) ^ 2 + (s * re + c * im) ^ 2 = re ^ 2 + im ^ 2 := by calc (c * re - s * im) ^ 2 + (s * re + c * im) ^ 2 = (c ^ 2 + s ^ 2) * (re ^ 2 + im ^ 2) := by ring
  _ = 1 * (re ^ 2 + im ^ 2) := by rw [hunit]
  _ = re ^ 2 + im ^ 2 := by ring
end UniquantProofs.Step292
