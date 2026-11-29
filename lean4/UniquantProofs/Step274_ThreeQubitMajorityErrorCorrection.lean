module
public import UniquantProofs.Step273_QuantumTeleportationBellParity
import Mathlib.Tactic.Linarith
namespace UniquantProofs.Step274
public theorem three_qubit_majority_vote_one {q1 q2 q3 : Int} (h1 : q1 = 1) (h2 : q2 = 1) (h0 : 0 <= q3) : 2 <= q1 + q2 + q3 := by linarith
end UniquantProofs.Step274
