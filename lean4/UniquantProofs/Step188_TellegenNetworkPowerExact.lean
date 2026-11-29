/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step187_DiscreteQuantumWalkUnitarity
public import Mathlib.Tactic.Ring

namespace UniquantProofs.Step188

open Finset UniquantProofs.Step168

public theorem edge_potential_node_sum {n m : Nat}
    (src dst : Fin m -> Fin n) (Q : Fin m -> Int) (H : Fin n -> Int) :
    ∑ e : Fin m, (H (dst e) - H (src e)) * Q e =
      ∑ v : Fin n, H v * netNodeFlux src dst Q v := by
  unfold netNodeFlux
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [sub_mul, mul_sub]

public theorem tellegen_network_power_conservation {n m : Nat}
    (src dst : Fin m -> Fin n) (Q : Fin m -> Int) (H : Fin n -> Int)
    (hkirchhoff : forall v : Fin n, netNodeFlux src dst Q v = 0) :
    ∑ e : Fin m, (H (dst e) - H (src e)) * Q e = 0 := by
  rw [edge_potential_node_sum]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [hkirchhoff v, mul_zero]

end UniquantProofs.Step188
