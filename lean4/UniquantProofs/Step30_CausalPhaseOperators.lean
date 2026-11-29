module

public import Mathlib.Tactic

@[expose] public section

set_option linter.style.header false
namespace Uniquant.CausalPhaseOperators

/-- **Causal stencil guarantee (`_stencil` in `phase_targets_quant.py`)**
Liegt ein Stützpunkt `q_right ≤ q_query - lag` mit `lag > 0`, dann ist
`q_right < q_query` strikt erfüllt (niemals zukünftige Messwerte). -/
theorem causal_stencil_strict_past (q_right q_query lag : ℝ)
    (hlag : 0 < lag) (hbound : q_right ≤ q_query - lag) :
    q_right < q_query := by
  linarith

/-- **Hierarchical weight normalization (`PhaseTargetOperator` in `phase_targets_quant.py`)**
Die Komponentenanteile `w_level / (w_level + w_inc)` und `w_inc / (w_level + w_inc)`
summieren sich für `w_level + w_inc ≠ 0` exakt zu `1`. -/
theorem component_weights_sum_one (w_level w_inc : ℝ) (hne : w_level + w_inc ≠ 0) :
    w_level / (w_level + w_inc) + w_inc / (w_level + w_inc) = 1 := by
  field_simp [hne]

/-- **Scale invariance of normalized residual under unit change** -/
theorem normalized_residual_unit_invariant (pred obs tol lam : ℝ)
    (htol : tol ≠ 0) (hlam : lam ≠ 0) :
    ((lam * pred - lam * obs) / (lam * tol)) ^ 2 = ((pred - obs) / tol) ^ 2 := by
  have h1 : (lam * pred - lam * obs) / (lam * tol) = (pred - obs) / tol := by
    field_simp [htol, hlam]
  rw [h1]

end Uniquant.CausalPhaseOperators
