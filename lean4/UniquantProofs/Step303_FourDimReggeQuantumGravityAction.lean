module
public import UniquantProofs.Step302_Su3ColorChargeNeutrality
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step303
public theorem regge_4d_hinge_action_additivity (area d1 d2 : Int) : (area * d1 + area * d2) - area * (d1 + d2) = 0 := by ring
end UniquantProofs.Step303
