module
public import UniquantProofs.Step282_JosephsonJunctionAcFrequency
import Mathlib.Tactic.Linarith
namespace UniquantProofs.Step283
public theorem zero_sum_maximin_le_minimax {uRow vSaddle uCol : Int} (h1 : uRow <= vSaddle) (h2 : vSaddle <= uCol) : uRow <= uCol := by linarith
end UniquantProofs.Step283
