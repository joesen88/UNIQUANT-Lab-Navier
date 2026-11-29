/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step164_D3Q27IntegerWeightsAndBounceBack
public import Mathlib.Logic.Equiv.Defs

namespace UniquantProofs.Step165

open Finset UniquantProofs.Step162

public theorem streaming_bijection_conserves_sum {Ω : Type*} [Fintype Ω]
    (σ : Ω ≃ Ω) (f : Ω → ℤ) :
    ∑ ω : Ω, f (σ ω) = ∑ ω : Ω, f ω :=
  Equiv.sum_comp σ f

public theorem global_3d_grid_1512_conservation {Ω : Type*} [Fintype Ω]
    (σ : Ω ≃ Ω) (z : Ω → ℤ) :
    (∑ ω : Ω, (1512 * (roundedStep1512 (z (σ ω))).1 + (roundedStep1512 (z (σ ω))).2)) =
      ∑ ω : Ω, z ω := by
  rw [streaming_bijection_conserves_sum σ
    (fun ω => 1512 * (roundedStep1512 (z ω)).1 + (roundedStep1512 (z ω)).2)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  exact (roundedStep1512_exact_and_bounded (z ω)).1

end UniquantProofs.Step165
