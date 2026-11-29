module

public import Mathlib.Tactic

@[expose] public section

set_option linter.style.header false
namespace Uniquant.ProgramRoadmap

/-- **Die 5 Säulen des UNIQUANT-Forschungsprogramms (how_it_could_be / all_at_once_maybe)**
Bündelt Zustandsraum `S`, Beobachtungsraum `O`, Invariante `Inv`,
Beobachter-Projektion `proj`, Brücken-Bedingung `Bridge` und
vorab definiertes Falsifikations-Prädikat `Falsified`. -/
structure ProgramPillar (S O : Type*) where
  Inv : S → Prop
  proj : S → O
  Bridge : O → Prop
  Falsified : O → Prop
  bridge_implies_not_falsified : ∀ s : S, Inv s → Bridge (proj s) → ¬ Falsified (proj s)

/-- **Falsifizierbarkeits-Satz (Pre-Registered Protocol Soundness)**
Tritt in einer Beobachtung `o = proj s` eines invarianten Zustands `s`
das vorab festgelegte Falsifikations-Kriterium `Falsified o` ein,
so ist die Brücken-Hypothese `Bridge o` zwingend widerlegt. -/
theorem falsification_refutes_bridge {S O : Type*} (P : ProgramPillar S O)
    (s : S) (h_inv : P.Inv s) (h_obs : P.Falsified (P.proj s)) :
    ¬ P.Bridge (P.proj s) := by
  intro h_bridge
  exact P.bridge_implies_not_falsified s h_inv h_bridge h_obs

/-- **Stufen-Komposition (Verlustfreie Verkettung zweier Programmstufen)**
Führt Stufe 1 von `S₁` nach `S₂` unter Erhalt der Invariante und Stufe 2
von `S₂` nach `S₃`, so bleibt die Gesamt-Invariante über beide Stufen erhalten. -/
theorem compose_program_stages {S₁ S₂ S₃ : Type*}
    (Inv₁ : S₁ → Prop) (Inv₂ : S₂ → Prop) (Inv₃ : S₃ → Prop)
    (step₁ : S₁ → S₂) (step₂ : S₂ → S₃)
    (h₁ : ∀ x, Inv₁ x → Inv₂ (step₁ x))
    (h₂ : ∀ y, Inv₂ y → Inv₃ (step₂ y)) :
    ∀ x, Inv₁ x → Inv₃ (step₂ (step₁ x)) :=
  fun x hx => h₂ (step₁ x) (h₁ x hx)

end Uniquant.ProgramRoadmap
