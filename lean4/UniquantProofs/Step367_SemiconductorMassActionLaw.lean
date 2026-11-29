module
public import UniquantProofs.Step366_QuantumHallConductancePlateaus
import Mathlib.Tactic.Linarith
namespace UniquantProofs.Step367
public theorem semiconductor_doping_balance {n p niSq : Int} (hmass : n * p = niSq) (hni : 0 < niSq) (hn : 0 < n) : 0 < p := by nlinarith
end UniquantProofs.Step367
