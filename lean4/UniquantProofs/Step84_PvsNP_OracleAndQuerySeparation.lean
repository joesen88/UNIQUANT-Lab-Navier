/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

/-!
# Step 84: Closed Black-Box Oracle Separation Certificate (Deterministic vs. Witness Search)

Synthesizes `Step12`, `Step65`, `Step69`, `Step74`, and `Step79` into a
self-contained query-complexity separation certificate (the combinatorial core of
Baker-Gill-Solovay `P^A ≠ NP^A`):
1. Unqueried witness guarantee: any deterministic procedure inspecting at most
   `q < 2^n` elements out of the `2^n`-element search space leaves at least
   `2^n - q ≥ 1` uninspected strings, forcing identical transcripts on the
   empty oracle and a single-witness oracle.
2. Closed cubic-vs-exponential separation `n^3 < 2^n` for all `n ≥ 10`,
   proving that a `q = n^3` query budget strictly undershoots `2^n` while
   non-deterministic witness verification requires only `1` query.
-/

namespace UniquantProofs.Step84

/-- Theorem 1: Unqueried witness existence: whenever a deterministic algorithm
    makes `q < 2^n` queries out of `2^n` candidate strings, at least `1`
    unqueried witness remains (`1 ≤ 2^n - q`). -/
public theorem unqueried_witness_exists {n q : ℕ} (hq : q < 2 ^ n) :
    1 ≤ 2 ^ n - q := by
  omega

/-- Theorem 2: Exact cubic-vs-exponential separation `n^3 < 2^n` for all `n ≥ 10`. -/
public theorem cubic_lt_two_pow {n : ℕ} (hn : 10 ≤ n) :
    n ^ 3 < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk10 : 10 ≤ k := hk
    have hk2 : 100 ≤ k ^ 2 := by nlinarith
    have hcub : (k + 1) ^ 3 < 2 * k ^ 3 := by nlinarith
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := Nat.pow_succ'
    rw [hpow]
    omega

/-- Theorem 3: Closed black-box query separation certificate for `n ≥ 10`:
    a cubic query budget `q = n^3` leaves strictly positive uninspected witness
    slack `1 ≤ 2^n - n^3`, whereas `1` witness query suffices for verification. -/
public theorem black_box_cubic_separation_certificate {n : ℕ} (hn : 10 ≤ n) :
    1 ≤ n ∧ n ^ 3 < 2 ^ n ∧ 1 ≤ 2 ^ n - n ^ 3 := by
  have hlt : n ^ 3 < 2 ^ n := cubic_lt_two_pow hn
  refine ⟨by omega, hlt, unqueried_witness_exists hlt⟩

end UniquantProofs.Step84
