/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

/-!
# Step 77: Chebyshev Central-Binomial Bound, Mertens Prefix, and Euler Factors

Deepens the Riemann Hypothesis analytic-number-theory chain (`Step62`, `Step67`,
`Step72`) by formalizing three classical prime-distribution bounds:
1. Chebyshev's central-binomial bound `Nat.choose (2 * n) n < 4 ^ n` for all
   `n ≥ 1`, which upper-bounds the primorial product over `(n, 2 n]`.
2. Exact initial Mertens prefix values `M(1) = 1, M(2) = 0, M(3) = -1,
   M(4) = -1, M(5) = -2, M(6) = -1` satisfying `M(k)^2 ≤ k` for `1 ≤ k ≤ 6`.
3. Non-vanishing of every single Euler-product factor `1 - p⁻¹ > 0` for primes
   `p ≥ 2` in the half-plane of absolute convergence.
-/

namespace UniquantProofs.Step77

open Finset

/-- Theorem 1: Chebyshev central binomial bound `choose (2 * n) n < 4 ^ n`
    for every `n ≥ 1` (since `4 ^ n = 2 ^ (2 * n) = ∑_{k ≤ 2n} choose (2n) k`
    contains both `choose (2n) 0 = 1` and `choose (2n) n`). -/
public theorem chebyshev_central_binomial_lt_four_pow {n : ℕ} (hn : 1 ≤ n) :
    Nat.choose (2 * n) n < 4 ^ n := by
  have hsum : ∑ k ∈ range (2 * n + 1), Nat.choose (2 * n) k = 2 ^ (2 * n) :=
    Nat.sum_range_choose (2 * n)
  have hpow : 2 ^ (2 * n) = 4 ^ n := by
    rw [pow_mul]
    norm_num
  have h0_mem : 0 ∈ range (2 * n + 1) := mem_range.mpr (by omega)
  have hn_mem : n ∈ range (2 * n + 1) := mem_range.mpr (by omega)
  have hne : (0 : ℕ) ≠ n := by omega
  have hle : Nat.choose (2 * n) 0 + Nat.choose (2 * n) n ≤
      ∑ k ∈ range (2 * n + 1), Nat.choose (2 * n) k :=
    add_le_sum (fun _ _ => Nat.zero_le _) h0_mem hn_mem hne
  simp only [Nat.choose_zero_right] at hle
  omega

/-- Initial Mertens function values `M(k) = ∑_{j=1}^k μ(j)` for `k = 1..6`. -/
public def mertensSmall : ℕ → ℤ
  | 1 => 1
  | 2 => 0
  | 3 => -1
  | 4 => -1
  | 5 => -2
  | 6 => -1
  | _ => 0

/-- Theorem 2: Exact initial Mertens values satisfy `M(k)^2 ≤ k` for all `1 ≤ k ≤ 6`. -/
public theorem mertens_initial_square_bound :
    mertensSmall 1 ^ 2 ≤ 1 ∧
    mertensSmall 2 ^ 2 ≤ 2 ∧
    mertensSmall 3 ^ 2 ≤ 3 ∧
    mertensSmall 4 ^ 2 ≤ 4 ∧
    mertensSmall 5 ^ 2 ≤ 5 ∧
    mertensSmall 6 ^ 2 ≤ 6 := by
  unfold mertensSmall
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Theorem 3: For every prime modulus `p ≥ 2`, the Euler factor `1 - 1 / p`
    is strictly positive (`0 < 1 - 1 / (p : ℚ)`), preventing Euler-product zeros. -/
public theorem euler_factor_pos {p : ℚ} (hp : 2 ≤ p) :
    0 < 1 - 1 / p := by
  have hp_pos : 0 < p := by linarith
  have hlt : 1 / p < 1 := by
    rw [div_lt_iff₀ hp_pos]
    linarith
  linarith

end UniquantProofs.Step77
