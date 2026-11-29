module
public import UniquantProofs.Step286_ShannonChannelCapacityMargin
import Mathlib.Tactic.Linarith
namespace UniquantProofs.Step287
public theorem boltzmann_entropy_arrow {s0 s1 s2 : Int} (h01 : s0 <= s1) (h12 : s1 <= s2) : s0 <= s2 := by linarith
end UniquantProofs.Step287
