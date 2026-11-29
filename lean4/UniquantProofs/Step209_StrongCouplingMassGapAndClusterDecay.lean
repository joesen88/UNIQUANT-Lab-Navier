/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step208_TransferMatrixReflectionPositivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

namespace UniquantProofs.Step209

public theorem mmatrix_spectral_mass_gap_margin
    {diag hop gap ampSq : Int}
    (hdom : gap <= diag - hop) (hgap : 0 < gap) (hamp : 0 < ampSq) :
    0 < (diag - hop) * ampSq := by
  nlinarith

public theorem strong_coupling_cluster_decay
    {beta denom : Int} (hbeta : 0 < beta) (hlt : beta < denom) (r : Nat) :
    (beta ^ (r + 1)) * (denom ^ r) < (beta ^ r) * (denom ^ (r + 1)) := by
  have hdenom : 0 < denom := by linarith
  have hpow : 0 < (beta ^ r) * (denom ^ r) := by positivity
  have hid1 : (beta ^ (r + 1)) * (denom ^ r) = beta * ((beta ^ r) * (denom ^ r)) := by
    rw [pow_succ]; ring
  have hid2 : (beta ^ r) * (denom ^ (r + 1)) = denom * ((beta ^ r) * (denom ^ r)) := by
    rw [pow_succ]; ring
  rw [hid1, hid2]
  nlinarith

end UniquantProofs.Step209
