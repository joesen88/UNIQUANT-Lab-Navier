module
public import UniquantProofs.Step376_GrapheneDiracConeLinearDispersion
import Mathlib.Tactic.Linarith
namespace UniquantProofs.Step377
public theorem heisenberg_ferromagnet_aligned_min {jEx s1 s2 : Int} (hj : 0 < jEx) (hs : s1 * s2 <= s1 ^ 2) : -jEx * s1 ^ 2 <= -jEx * (s1 * s2) := by nlinarith
end UniquantProofs.Step377
