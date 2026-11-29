module
public import UniquantProofs.Step360_SignalProcessingAndControlCapstone
import Mathlib.Tactic.Linarith
namespace UniquantProofs.Step361
public theorem casimir_closer_plates_stronger {d1 d2 cCas : Int} (hd1 : 0 < d1) (hd12 : d1 < d2) (hc : 0 < cCas) : cCas * d1 ^ 4 < cCas * d2 ^ 4 := by nlinarith [mul_pos hd1 hd1, mul_pos (show 0 < d2 by linarith) (show 0 < d2 by linarith)]
end UniquantProofs.Step361
