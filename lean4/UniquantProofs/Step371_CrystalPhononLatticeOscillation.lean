module
public import UniquantProofs.Step370_TopologicalMatterAndSemiconductorsCapstone
import Mathlib.Tactic.Linarith
namespace UniquantProofs.Step371
public theorem phonon_harmonic_chain_nonneg (kSpring u1 u2 : Int) (hk : 0 <= kSpring) : 0 <= kSpring * (u2 - u1) ^ 2 := by positivity
end UniquantProofs.Step371
