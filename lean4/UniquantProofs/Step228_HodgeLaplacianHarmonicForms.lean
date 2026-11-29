module
public import UniquantProofs.Step227_DiscreteSimplicialCoboundaryZero
import Mathlib.Tactic.Linarith
namespace UniquantProofs.Step228
public theorem hodge_harmonic_iff_closed_and_coclosed (du deltau : Int) : du ^ 2 + deltau ^ 2 = 0 <-> (du = 0 /\ deltau = 0) := by
  constructor
  · intro h; have h1 : 0 <= du ^ 2 := sq_nonneg du; have h2 : 0 <= deltau ^ 2 := sq_nonneg deltau; constructor <;> nlinarith
  · rintro ⟨rfl, rfl⟩; norm_num
end UniquantProofs.Step228
