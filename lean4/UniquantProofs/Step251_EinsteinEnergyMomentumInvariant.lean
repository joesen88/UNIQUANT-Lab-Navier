module
public import UniquantProofs.Step250_QuarterMillenniumGrandCapstone
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step251
public theorem einstein_energy_momentum_invariant {g b : Int} (hhyp : g ^ 2 - b ^ 2 = 1) (e pc : Int) : (g * e - b * pc) ^ 2 - (g * pc - b * e) ^ 2 = e ^ 2 - pc ^ 2 := by calc (g * e - b * pc) ^ 2 - (g * pc - b * e) ^ 2 = (g ^ 2 - b ^ 2) * (e ^ 2 - pc ^ 2) := by ring
  _ = 1 * (e ^ 2 - pc ^ 2) := by rw [hhyp]
  _ = e ^ 2 - pc ^ 2 := by ring
end UniquantProofs.Step251
