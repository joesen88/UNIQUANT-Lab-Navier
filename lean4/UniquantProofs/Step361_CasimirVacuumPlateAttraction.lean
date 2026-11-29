module
public import UniquantProofs.Step360_SignalProcessingAndControlCapstone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
namespace UniquantProofs.Step361
public theorem casimir_closer_plates_stronger {d1 d2 cCas : Int} (hd1 : 0 < d1) (hd12 : d1 < d2) (hc : 0 < cCas) : cCas * d1 ^ 4 < cCas * d2 ^ 4 := by nlinarith [show (0 : Int) < d1 ^ 2 by positivity, show (0 : Int) < d2 ^ 2 by positivity]
end UniquantProofs.Step361
