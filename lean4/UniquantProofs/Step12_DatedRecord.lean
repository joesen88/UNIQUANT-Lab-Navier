module

public import Mathlib.Data.List.Pairwise
public import Mathlib.Tactic

@[expose] public section

set_option linter.style.header false
namespace Uniquant.DatedRecord

/-- **Epochen-Anker & Offset-Eindeutigkeit (A Dated Record)**
Relativ zu einem festen Epochen-Anker `A₀ : ℤ` bestimmt der ganzzahlige
Offset `Δk` die absolute Quantenadresse `A = A₀ + Δk` injektiv. -/
theorem epoch_offset_injective (A₀ : ℤ) :
    Function.Injective (fun Δk : ℤ => A₀ + Δk) := by
  intro k₁ k₂ h
  linarith

/-- **Schutz vor Index-Verschiebung (Ursprungs-Invarianz von Zeitspannen)**
Wird der Epochen-Ursprung um `δ : ℤ` verschoben (`A ↦ A + δ`), bleibt jede
Ereignisdauer `A₂ - A₁` exakt erhalten. -/
theorem shift_invariance_of_intervals (A₁ A₂ δ : ℤ) :
    (A₂ + δ) - (A₁ + δ) = A₂ - A₁ := by
  ring

/-- **Reproduzierbare Rückgewinnung eines Zeitstempels aus Anker und Offset** -/
theorem epoch_roundtrip (A₀ A : ℤ) :
    A₀ + (A - A₀) = A := by
  ring

/-- **Kausale Ereigniskette (Strikte Chronologie)**
Ist eine Liste von Zeitstempeln streng monoton steigend (`Pairwise (· < ·)`),
so liegt jedes frühere Ereignis strikt vor jedem späteren Ereignis. -/
theorem causal_chain_ordered {ts : List ℤ} (h : ts.Pairwise (· < ·))
    {i j : ℕ} (hi : i < ts.length) (hj : j < ts.length) (hij : i < j) :
    ts[i] < ts[j] :=
  List.Pairwise.rel_get_of_lt h hij

end Uniquant.DatedRecord
