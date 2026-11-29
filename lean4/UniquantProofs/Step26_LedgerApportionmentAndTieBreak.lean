module

public import Mathlib.Tactic

@[expose] public section

set_option linter.style.header false
namespace Uniquant.LedgerApportionmentAndTieBreak

theorem donor_apportionment_exact_and_nonneg (A L R : ℤ)
    (hA : 0 ≤ A) (hL : 0 < L) (hR : 0 < R) :
    let lq := (A * L) / (L + R)
    let rq := (A * R) / (L + R)
    let unassigned := A - lq - rq
    let lq' := lq + unassigned
    lq' + rq = A ∧ 0 ≤ lq ∧ 0 ≤ rq := by
  dsimp only
  refine ⟨by ring, ?_, ?_⟩
  · exact Int.ediv_nonneg (mul_nonneg hA (le_of_lt hL)) (by linarith)
  · exact Int.ediv_nonneg (mul_nonneg hA (le_of_lt hR)) (by linarith)

theorem zero_flow_no_backlog (r D : ℤ) (hr1 : -D < r) (hr2 : r < D) :
    r.tdiv D = 0 ∧ r - D * (r.tdiv D) = r := by
  have ht : r.tdiv D = 0 := Int.tdiv_eq_zero_of_lt hr1 hr2
  exact ⟨ht, by rw [ht]; ring⟩

theorem ledger_two_cell_conservation (V₀ V₁ acc₀ acc₁ acc₂ : ℤ) :
    (V₀ + acc₀ - acc₁) + (V₁ + acc₁ - acc₂) = (V₀ + V₁) + (acc₀ - acc₂) := by
  ring

end Uniquant.LedgerApportionmentAndTieBreak
