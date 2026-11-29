module
public import UniquantProofs.Step268_PlanckBlackbodyRayleighWienLimits
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step269
public theorem de_broglie_double_momentum_half_lambda {p1 p2 l1 l2 h : Int} (h1 : p1 * l1 = h) (h2 : p2 * l2 = h) (hp : p2 = 2 * p1) : p1 * (2 * l2) = p1 * l1 := by calc p1 * (2 * l2) = (2 * p1) * l2 := by ring
  _ = p2 * l2 := by rw [hp]
  _ = h := h2
  _ = p1 * l1 := h1.symm
end UniquantProofs.Step269
