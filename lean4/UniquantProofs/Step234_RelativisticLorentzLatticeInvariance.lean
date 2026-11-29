module
public import UniquantProofs.Step233_DiscreteNoetherSymmetryAndConservation
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step234
public theorem lorentz_boost_interval_invariance {g b : Int} (hhyp : g ^ 2 - b ^ 2 = 1) (u x : Int) : (g * u - b * x) ^ 2 - (g * x - b * u) ^ 2 = u ^ 2 - x ^ 2 := by calc (g * u - b * x) ^ 2 - (g * x - b * u) ^ 2 = (g ^ 2 - b ^ 2) * (u ^ 2 - x ^ 2) := by ring
  _ = 1 * (u ^ 2 - x ^ 2) := by rw [hhyp]
  _ = u ^ 2 - x ^ 2 := by ring
end UniquantProofs.Step234
