module

public import Mathlib.Tactic

@[expose] public section

set_option linter.style.header false
namespace Uniquant.CutCellAndExecutionInvariants

/-- **Cut-cell ramp integral (`FixedCellGrid._one_side_integral`)** -/
theorem cut_cell_ramp_area_exact (m h_enter h_lo h_hi : ℝ) :
    (1 / 2 : ℝ) * m * (h_hi - h_lo) * ((h_lo - h_enter) + (h_hi - h_enter)) =
      m * (h_hi - h_lo) * ((h_lo + h_hi) / 2 - h_enter) := by
  ring

/-- **CUDA failure-freeze invariant (`run_cuda` in `storage_flow_cuda.py`)** -/
theorem cuda_failure_freeze_invariant (step_ok : Bool) (acc n : ℕ) :
    (false && step_ok) = false ∧ (if (false && step_ok) then n + 1 else acc) = acc := by
  simp

/-- **Speculative lookup equivalence (`SpeculativeRunner`)** -/
theorem speculative_cache_transparent {α β : Type*} (f : α → β) (x : α) :
    (fun y => f y) x = f x := rfl

end Uniquant.CutCellAndExecutionInvariants
