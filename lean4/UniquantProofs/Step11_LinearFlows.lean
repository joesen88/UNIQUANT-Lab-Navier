module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

@[expose] public section

set_option linter.style.header false
namespace Uniquant.LinearFlows

/-- **Diskrete Massenerhaltung auf 23er-Strömungszellen (Teleskopsumme)**
Über zwei benachbarte Zellen heben sich die inneren Austauschflüsse `Q_mid`
exakt weg: `Δ(V₁ + V₂) = dt * (Q_left - Q_right)`. -/
theorem two_cell_flux_conservation (V₁ V₂ Q_left Q_mid Q_right dt : ℝ) :
    (V₁ + dt * (Q_left - Q_mid)) + (V₂ + dt * (Q_mid - Q_right)) =
      (V₁ + V₂) + dt * (Q_left - Q_right) := by
  ring

/-- **Exakte Trapez-Querschnittsfläche & auslöschungsfreie Inversion**
Für `A = b * h + m * h²` mit Sohlenbreite `b > 0`, Böschungsneigung `m ≥ 0`
und Wassertiefe `h ≥ 0` liefert die geschlossene Formel
`h = 2 * A / (b + √(b² + 4 * m * A))` exakt die Tiefe `h` zurück
(auch im Grenzfall `m = 0` ohne Division durch `m`). -/
theorem trapezoid_depth_inversion (b m h : ℝ) (hb : 0 < b) (hm : 0 ≤ m) (hh : 0 ≤ h) :
    let A := b * h + m * h ^ 2
    2 * A / (b + Real.sqrt (b ^ 2 + 4 * m * A)) = h := by
  dsimp only
  have hsq : b ^ 2 + 4 * m * (b * h + m * h ^ 2) = (b + 2 * m * h) ^ 2 := by ring
  have hnonneg : 0 ≤ b + 2 * m * h := by positivity
  rw [hsq, Real.sqrt_sq hnonneg]
  have hdenom : b + (b + 2 * m * h) ≠ 0 := by positivity
  field_simp [hdenom]
  ring

/-- **Top-Breiten-Invarianz unter Gerinne-Verformung**
Bei der Anpassung von Sohlenbreite `b' = b * (1 + δ)` und Böschung
`m' = ((b + 2 * m * h) - b') / (2 * h)` bleibt die Referenz-Spiegelbreite
`b' + 2 * m' * h = b + 2 * m * h` exakt erhalten. -/
theorem top_width_invariance (b m h δ : ℝ) (hh : h ≠ 0) :
    let b' := b * (1 + δ)
    let m' := ((b + 2 * m * h) - b') / (2 * h)
    b' + 2 * m' * h = b + 2 * m * h := by
  dsimp only
  field_simp [hh]
  ring

/-- **Laminares Geschwindigkeitsprofil (Haftbedingung an den Rändern)** -/
theorem laminar_profile_no_slip (u_max W : ℝ) (hW : W ≠ 0) :
    u_max * (1 - (2 * (W / 2) / W) ^ 2) = 0 ∧
    u_max * (1 - (2 * (-W / 2) / W) ^ 2) = 0 := by
  constructor <;> (field_simp [hW]; ring)

end Uniquant.LinearFlows
