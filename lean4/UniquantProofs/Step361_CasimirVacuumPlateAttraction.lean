module
public import UniquantProofs.Step360_SignalProcessingAndControlCapstone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step361
public theorem casimir_closer_plates_stronger {d1 d2 cCas : Int} (hd1 : 0 < d1) (hd12 : d1 < d2) (hc : 0 < cCas) : cCas * d1 ^ 4 < cCas * d2 ^ 4 := by
  have h2 : d1 ^ 2 < d2 ^ 2 := by nlinarith
  have h4 : d1 ^ 4 < d2 ^ 4 := by
    have e1 : d1 ^ 4 = (d1 ^ 2) ^ 2 := by ring
    have e2 : d2 ^ 4 = (d2 ^ 2) ^ 2 := by ring
    rw [e1, e2]
    nlinarith [sq_nonneg d1]
  nlinarith
end UniquantProofs.Step361
