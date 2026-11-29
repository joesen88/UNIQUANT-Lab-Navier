module
public import UniquantProofs.Step255_Einstein1905AnnusMirabilisSynthesis
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step256
public theorem equivalence_principle_universal_free_fall {mi mg a g : Int} (heq : mi = mg) (hforce : mi * a = mg * g) : mg * (a - g) = 0 := by rw [heq] at hforce; calc mg * (a - g) = mg * a - mg * g := by ring
  _ = 0 := by rw [hforce]; ring
end UniquantProofs.Step256
