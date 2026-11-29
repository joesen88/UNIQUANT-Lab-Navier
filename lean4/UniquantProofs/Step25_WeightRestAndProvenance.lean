module

public import Mathlib.Tactic

@[expose] public section

set_option linter.style.header false
namespace Uniquant.WeightRestAndProvenance

theorem weight_main_rest_exact_sum (D m r u : ℤ) :
    let q_upd := (r + u).tdiv D
    let r' := (r + u) - D * q_upd
    D * (m + q_upd) + r' = D * m + r + u := by
  dsimp only
  ring

theorem integer_origin_shift_bijective (Δ : ℤ) :
    Function.Bijective (fun q : ℤ => q + Δ) :=
  ⟨fun _ _ h => by linarith, fun y => ⟨y - Δ, by ring⟩⟩

end Uniquant.WeightRestAndProvenance
