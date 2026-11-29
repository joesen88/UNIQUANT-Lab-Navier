module

public import Mathlib.Tactic

@[expose] public section

set_option linter.style.header false
namespace Uniquant.CorpusAndCalendarInvariants

/-- **Burrows' Delta: exact cancellation of corpus mean μ**
In jeder z-Score-Differenz `|(f_A - μ)/σ - (f_B - μ)/σ|` kürzt sich der
Referenz-Mittelwert `μ` exakt heraus: das Ergebnis hängt nur von `|f_A - f_B| / σ` ab. -/
theorem burrows_delta_mean_cancellation (fA fB μ σ : ℝ) (hσ : 0 < σ) :

    |(fA - μ) / σ - (fB - μ) / σ| = |fA - fB| / σ := by
  have h1 : (fA - μ) / σ - (fB - μ) / σ = (fA - fB) / σ := by ring
  rw [h1, abs_div, abs_of_pos hσ]

/-- **Consonant-sequence encoding (`anker_test.py`)**
Über `K = 9` Konsonantenklassen umfasst der Kodierungsraum aller Folgen
der Länge `0, 1, 2, 3` exakt `1 + 9 + 9² + 9³ = 820` eindeutige Indizes (`0 .. 819`). -/
theorem consonant_sequence_code_space :
    1 + 9 + 9 ^ 2 + 9 ^ 3 = 820 := by
  decide

/-- **Ancient Egyptian calendar & synodic beat formula (`README.md`)**
1. Die 3 Jahreszeiten zu je 4 Monaten à 30 Tagen plus 5 Epagomenen ergeben exakt 365 Tage.
2. Für `0 < T_sid < T_syn` ergibt der Kehrwert der Frequenzdifferenz `1/T_sid - 1/T_syn`
   exakt die synodische Schwebungsperiode `(T_sid * T_syn) / (T_syn - T_sid)`. -/
theorem egyptian_calendar_and_beat_period (T_sid T_syn : ℝ)
    (h1 : 0 < T_sid) (h2 : T_sid < T_syn) :
    3 * 4 * 30 + 5 = 365 ∧
    1 / (1 / T_sid - 1 / T_syn) = (T_sid * T_syn) / (T_syn - T_sid) := by
  refine ⟨by decide, ?_⟩
  have hdiff : T_syn - T_sid ≠ 0 := by linarith
  have hsyn : T_syn ≠ 0 := by linarith
  have hsid : T_sid ≠ 0 := by linarith
  field_simp [hdiff, hsyn, hsid]

/-- **Normalized rank score (`anker_test.py`)**
Für `1 ≤ r ≤ n` und `1 < n` liegt der normierte Rangplatz `(r - 1) / (n - 1)`
stets im geschlossenen Einheitsintervall `[0, 1]`. -/
theorem normalized_rank_bounds (r n : ℝ) (hr1 : 1 ≤ r) (hrn : r ≤ n) (hn : 1 < n) :
    0 ≤ (r - 1) / (n - 1) ∧ (r - 1) / (n - 1) ≤ 1 := by
  have hdenom : 0 < n - 1 := by linarith
  refine ⟨div_nonneg (by linarith) (le_of_lt hdenom), ?_⟩
  rw [div_le_one hdenom]
  linarith

end Uniquant.CorpusAndCalendarInvariants
