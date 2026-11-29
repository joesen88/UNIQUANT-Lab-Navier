/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step169_Uniquant23LeapCatalogAndCardSwap

namespace UniquantProofs.Step170

open UniquantProofs.Step162 UniquantProofs.Step164 UniquantProofs.Step165
open UniquantProofs.Step167 UniquantProofs.Step168 UniquantProofs.Step169

public theorem grand_unified_linear_laminar_theorem
    {Ω : Type*} [Fintype Ω] (σ : Ω ≃ Ω) (z : Ω → ℤ)
    {b_num b_den f_pos f_neg : ℤ}
    (hb0 : 0 ≤ b_num) (hb1 : b_num ≤ b_den) (hp : 0 ≤ f_pos) (hn : 0 ≤ f_neg)
    {n m : ℕ} (src dst : Fin m → Fin n) (Q : Fin m → ℤ)
    (sigma0 v a t total P : ℤ) (hP : 0 < P) :
    (∑ ω : Ω, (1512 * (roundedStep1512 (z (σ ω))).1 + (roundedStep1512 (z (σ ω))).2)) = ∑ ω : Ω, z ω ∧
    0 ≤ dampedFlip1D b_num b_den f_pos f_neg (f_pos - f_neg) ∧
    ∑ u : Fin n, netNodeFlux src dst Q u = 0 ∧
    fourNumberPos sigma0 v a (t + 2) - 2 * fourNumberPos sigma0 v a (t + 1) + fourNumberPos sigma0 v a t = 2 * a ∧
    -(P / 2) ≤ (cardSwapReset total P).2 := by
  refine ⟨global_3d_grid_1512_conservation σ z, ?_,
    pipe_network_exact_conservation src dst Q,
    four_number_law_exact_accel sigma0 v a t, ?_⟩
  · exact (damped1D_positivity_and_no_blowup hb0 hb1 hp hn).1
  · exact (card_swap_23yr_bounded total P hP).2.1

#print axioms grand_unified_linear_laminar_theorem

end UniquantProofs.Step170
