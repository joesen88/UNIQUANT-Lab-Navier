module

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Tactic

@[expose] public section

set_option linter.style.header false
namespace Uniquant.Base23Arithmetic

/-- **Basis-23-Stellenwertsystem (Integer Time Counting 1–23 Scale)**
Jede natürliche Zahl `n` zerfällt eindeutig in einen 23er-Quotienten und eine
Basis-23-Ziffer `n % 23 < 23`. -/
theorem base23_div_mod_unique (n : ℕ) :
    23 * (n / 23) + n % 23 = n ∧ n % 23 < 23 :=
  ⟨Nat.div_add_mod n 23, Nat.mod_lt n (by decide)⟩

/-- **Exakte Rekonstruktion aus Basis-23-Ziffern**
Die Liste der Basis-23-Ziffern `Nat.digits 23 n` rekonstruiert `n` verlustfrei. -/
theorem base23_digits_roundtrip (n : ℕ) :
    Nat.ofDigits 23 (Nat.digits 23 n) = n :=
  Nat.ofDigits_digits 23 n

/-- **Warum Zeit relativ ist: Globale Takt-Skalierungsinvarianz**
Skaliert man das Zeitquant `q` und alle Zeitpunkte `t` gemeinsam mit demselben
Faktor `λ ≠ 0`, bleibt jede diskrete Zeitadresse `⌊(λt)/(λq) + 1/2⌋`
exakt unverändert. -/
theorem global_tick_scale_invariance (t q lam : ℝ) (hlam : lam ≠ 0) :
    ⌊(lam * t) / (lam * q) + 1 / 2⌋ = ⌊t / q + 1 / 2⌋ := by
  have hdiv : (lam * t) / (lam * q) = t / q := mul_div_mul_left t q hlam
  rw [hdiv]

/-- **Invarianz dimensionsloser Zeitverhältnisse unter Takt-Skalierung** -/
theorem time_ratio_scale_invariance (t₁ t₂ q lam : ℝ)
    (ht₂ : t₂ ≠ 0) (hq : q ≠ 0) (hlam : lam ≠ 0) :
    ((lam * t₁) / (lam * q)) / ((lam * t₂) / (lam * q)) = t₁ / t₂ := by
  field_simp [ht₂, hq, hlam]

end Uniquant.Base23Arithmetic
