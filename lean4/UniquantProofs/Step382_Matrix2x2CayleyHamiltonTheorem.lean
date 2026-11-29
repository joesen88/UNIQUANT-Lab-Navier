module
public import UniquantProofs.Step381_Discrete3DNavierStokesEnergyDissipation
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step382
public theorem cayley_hamilton_2x2_exact (a b c d : Int) : (a * a + b * c) - (a + d) * a + (a * d - b * c) = 0 /\ (a * b + b * d) - (a + d) * b = 0 /\ (c * a + d * c) - (a + d) * c = 0 /\ (c * b + d * d) - (a + d) * d + (a * d - b * c) = 0 := by refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
end UniquantProofs.Step382
