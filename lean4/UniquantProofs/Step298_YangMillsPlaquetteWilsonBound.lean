module
public import UniquantProofs.Step297_NavierStokesViscousEnstrophyDissipation
import Mathlib.Tactic.Linarith
namespace UniquantProofs.Step298
public theorem yang_mills_action_nonneg {beta theta : Int} (hb : 0 <= beta) : 0 <= beta * theta ^ 2 := by positivity
end UniquantProofs.Step298
