/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step162_Integer3DFlipCore1512
public import Mathlib.Tactic.Ring

namespace UniquantProofs.Step163

open Finset UniquantProofs.Step162

public theorem flip_axis_pair_sum (f_pos f_neg W N cm cF R_pos R_neg : ℤ) :
    flipNumerator1512 f_pos f_neg W N cm cF R_pos +
      flipNumerator1512 f_neg f_pos W N (-cm) (-cF) R_neg =
    14 * W * N + R_pos + R_neg := by
  unfold flipNumerator1512
  ring

@[expose] public def passiveSpeciesAxisPair (s_pos s_neg W S_tot R_pos R_neg : ℤ) : ℤ × ℤ :=
  (252 * (s_neg - s_pos) + 7 * W * S_tot + R_pos,
   252 * (s_pos - s_neg) + 7 * W * S_tot + R_neg)

public theorem lattice13_exact_mass_and_passive_conservation
    (f_pos f_neg s_pos s_neg W R_f_pos R_f_neg R_s_pos R_s_neg : Fin 13 → ℤ)
    (cm cF : Fin 13 → ℤ) (N S_tot : ℤ)
    (hW : ∑ a : Fin 13, 14 * W a = 1512) :
    (∑ a : Fin 13, (flipNumerator1512 (f_pos a) (f_neg a) (W a) N (cm a) (cF a) (R_f_pos a) +
      flipNumerator1512 (f_neg a) (f_pos a) (W a) N (-cm a) (-cF a) (R_f_neg a))) =
      1512 * N + ∑ a : Fin 13, (R_f_pos a + R_f_neg a) ∧
    (∑ a : Fin 13, ((passiveSpeciesAxisPair (s_pos a) (s_neg a) (W a) S_tot (R_s_pos a) (R_s_neg a)).1 +
      (passiveSpeciesAxisPair (s_pos a) (s_neg a) (W a) S_tot (R_s_pos a) (R_s_neg a)).2)) =
      1512 * S_tot + ∑ a : Fin 13, (R_s_pos a + R_s_neg a) := by
  refine ⟨?_, ?_⟩
  · have h1 : ∀ a : Fin 13,
        flipNumerator1512 (f_pos a) (f_neg a) (W a) N (cm a) (cF a) (R_f_pos a) +
        flipNumerator1512 (f_neg a) (f_pos a) (W a) N (-cm a) (-cF a) (R_f_neg a) =
        (14 * W a) * N + (R_f_pos a + R_f_neg a) := fun a => by
      rw [flip_axis_pair_sum]; ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, hW]
  · have h2 : ∀ a : Fin 13,
        (passiveSpeciesAxisPair (s_pos a) (s_neg a) (W a) S_tot (R_s_pos a) (R_s_neg a)).1 +
        (passiveSpeciesAxisPair (s_pos a) (s_neg a) (W a) S_tot (R_s_pos a) (R_s_neg a)).2 =
        (14 * W a) * S_tot + (R_s_pos a + R_s_neg a) := fun a => by
      unfold passiveSpeciesAxisPair; ring
    simp_rw [h2, Finset.sum_add_distrib, ← Finset.sum_mul, hW]

end UniquantProofs.Step163

@[expose] public def passiveSpeciesAxisPair (s_pos s_neg W S_tot R_pos R_neg : ℤ) : ℤ × ℤ :=
  (252 * (s_neg - s_pos) + 7 * W * S_tot + R_pos,
   252 * (s_pos - s_neg) + 7 * W * S_tot + R_neg)

public theorem lattice13_exact_mass_and_passive_conservation
    (f_pos f_neg s_pos s_neg W R_f_pos R_f_neg R_s_pos R_s_neg : Fin 13 → ℤ)
    (cm cF : Fin 13 → ℤ) (N S_tot : ℤ)
    (hW : ∑ a : Fin 13, 14 * W a = 1512) :
    (∑ a : Fin 13, (flipNumerator1512 (f_pos a) (f_neg a) (W a) N (cm a) (cF a) (R_f_pos a) +
      flipNumerator1512 (f_neg a) (f_pos a) (W a) N (-cm a) (-cF a) (R_f_neg a))) =
      1512 * N + ∑ a : Fin 13, (R_f_pos a + R_f_neg a) ∧
    (∑ a : Fin 13, ((passiveSpeciesAxisPair (s_pos a) (s_neg a) (W a) S_tot (R_s_pos a) (R_s_neg a)).1 +
      (passiveSpeciesAxisPair (s_pos a) (s_neg a) (W a) S_tot (R_s_pos a) (R_s_neg a)).2)) =
      1512 * S_tot + ∑ a : Fin 13, (R_s_pos a + R_s_neg a) := by
  refine ⟨?_, ?_⟩
  · have h1 : ∀ a : Fin 13,
        flipNumerator1512 (f_pos a) (f_neg a) (W a) N (cm a) (cF a) (R_f_pos a) +
        flipNumerator1512 (f_neg a) (f_pos a) (W a) N (-cm a) (-cF a) (R_f_neg a) =
        (14 * W a) * N + (R_f_pos a + R_f_neg a) := fun a => by
      rw [flip_axis_pair_sum]; ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, hW]
  · have h2 : ∀ a : Fin 13,
        (passiveSpeciesAxisPair (s_pos a) (s_neg a) (W a) S_tot (R_s_pos a) (R_s_neg a)).1 +
        (passiveSpeciesAxisPair (s_pos a) (s_neg a) (W a) S_tot (R_s_pos a) (R_s_neg a)).2 =
        (14 * W a) * S_tot + (R_s_pos a + R_s_neg a) := fun a => by
      unfold passiveSpeciesAxisPair; ring
    simp_rw [h2, Finset.sum_add_distrib, ← Finset.sum_mul, hW]

end UniquantProofs.Step163
