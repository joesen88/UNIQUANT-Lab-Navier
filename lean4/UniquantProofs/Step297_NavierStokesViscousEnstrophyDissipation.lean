module
public import UniquantProofs.Step296_RiemannianGaussBonnetDiscreteCurvature
import Mathlib.Tactic.Linarith
namespace UniquantProofs.Step297
public theorem viscous_enstrophy_strict_decay {eNext eCurr nu gradSq : Int} (hbal : eNext + nu * gradSq = eCurr) (hnu : 0 < nu) (hg : 0 < gradSq) : eNext < eCurr := by nlinarith
end UniquantProofs.Step297
