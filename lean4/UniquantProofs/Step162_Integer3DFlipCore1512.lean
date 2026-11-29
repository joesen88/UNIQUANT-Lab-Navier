/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith

namespace UniquantProofs.Step162

open Finset

/-- Raw numerator `z_i` for the 13-axis 3D integer flip core with denominator `1512`. -/
@[expose] public def flipNumerator1512 (f_self f_opp W N cm cF R : ℤ) : ℤ :=
  108 * (f_opp - f_self) + 7 * W * N + 24 * W * cm + 21 * W * cF + R

/-- Rounded integer step `g_i = floor((z_i + 756) / 1512)` and symmetric remainder `R_new = z_i - 1512 * g_i`. -/
@[expose] public def roundedStep1512 (z : ℤ) : ℤ × ℤ :=
  let g := (z + 756) / 1512
  (g, z - 1512 * g)

public theorem roundedStep1512_exact_and_bounded (z : ℤ) :
    let st := roundedStep1512 z
    1512 * st.1 + st.2 = z ∧ -756 ≤ st.2 ∧ st.2 < 756 := by
  unfold roundedStep1512
  dsimp only
  omega

public theorem lattice3d_1512_total_conservation {k : ℕ} (z : Fin k → ℤ) :
    ∑ i : Fin k, (1512 * (roundedStep1512 (z i)).1 + (roundedStep1512 (z i)).2) =
      ∑ i : Fin k, z i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (roundedStep1512_exact_and_bounded (z i)).1

end UniquantProofs.Step162
