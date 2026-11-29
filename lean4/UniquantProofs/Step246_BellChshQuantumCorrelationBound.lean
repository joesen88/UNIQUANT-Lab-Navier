module
public import UniquantProofs.Step245_AppliedSystemsAndCryptographySynthesis
import Mathlib.Tactic.LinearCombination
namespace UniquantProofs.Step246
public theorem bell_chsh_classical_square_four {a0 a1 b0 b1 : Int} (ha0 : a0 ^ 2 = 1) (ha1 : a1 ^ 2 = 1) (hb0 : b0 ^ 2 = 1) (hb1 : b1 ^ 2 = 1) : (a0 * (b0 + b1) + a1 * (b0 - b1)) ^ 2 = 4 := by linear_combination (b0 + b1) ^ 2 * ha0 + (b0 - b1) ^ 2 * ha1 + (2 + 2 * a0 * a1) * hb0 + (2 - 2 * a0 * a1) * hb1
end UniquantProofs.Step246
