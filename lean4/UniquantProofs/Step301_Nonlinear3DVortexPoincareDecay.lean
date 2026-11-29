module
public import UniquantProofs.Step300_TricentennialUniquantGrandCapstone
import Mathlib.Tactic.Linarith
namespace UniquantProofs.Step301
public theorem poincare_critical_enstrophy_decay {cP omegaSq nuGradSq : Int} (hpoinc : cP * omegaSq <= nuGradSq) (hc : 0 < cP) (ho : 0 < omegaSq) : 0 < nuGradSq := by nlinarith
end UniquantProofs.Step301
