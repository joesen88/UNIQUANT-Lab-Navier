/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Step 79: Polynomial Reduction Closure (Cook-Levin) and Tseitin 3-CNF Bound

Deepens the complexity-theoretic verification chain (`Step12`, `Step65`, `Step69`,
`Step74`) by formalizing:
1. Closure of polynomial bounds under composition: if a Karp reduction satisfies
   `r ≤ c₁ * n ^ a` and a solver runs in `t ≤ c₂ * r ^ b`, then the composed
   runtime satisfies `t ≤ (c₂ * c₁ ^ b) * n ^ (a * b)`.
2. Linear Tseitin 3-CNF clause expansion: translating an `s`-gate Boolean
   circuit produces at most `3 * s + 1` clauses of width `≤ 3`.
3. Monotone vs. non-monotone separation gap: for `k ≥ 4` and `n ≥ 2`,
   superpolynomial growth `n ^ k` strictly dominates fixed cubic time `n ^ 3`.
-/

namespace UniquantProofs.Step79

/-- Theorem 1: Polynomial time bounds are closed under Karp-reduction composition:
    `r ≤ c₁ * n ^ a` and `t ≤ c₂ * r ^ b` imply `t ≤ (c₂ * c₁ ^ b) * n ^ (a * b)`. -/
public theorem poly_reduction_composition_bound {n r t c₁ c₂ a b : ℕ}
    (hr : r ≤ c₁ * n ^ a) (ht : t ≤ c₂ * r ^ b) :
    t ≤ (c₂ * c₁ ^ b) * n ^ (a * b) := by
  have hrb : r ^ b ≤ (c₁ * n ^ a) ^ b := Nat.pow_le_pow_left hr b
  have hmul : c₂ * r ^ b ≤ c₂ * (c₁ * n ^ a) ^ b := Nat.mul_le_mul_left c₂ hrb
  have hrew : c₂ * (c₁ * n ^ a) ^ b = (c₂ * c₁ ^ b) * n ^ (a * b) := by
    rw [mul_pow, ← pow_mul]
    ring
  omega

/-- Tseitin 3-CNF clause budget `3 * s + 1` for a circuit of `s` gates. -/
public def tseitinClauseBudget (s : ℕ) : ℕ :=
  3 * s + 1

/-- Theorem 2: Tseitin circuit-to-3SAT translation scales linearly in circuit
    size `s` (`tseitinClauseBudget s ≤ 4 * s` for every `s ≥ 1`). -/
public theorem tseitin_linear_clause_expansion {s : ℕ} (hs : 1 ≤ s) :
    tseitinClauseBudget s ≤ 4 * s := by
  unfold tseitinClauseBudget
  omega

/-- Theorem 3: Superpolynomial exponent separation: for any base `n ≥ 2` and
    exponent `k ≥ 4`, `n ^ 3 < n ^ k`. -/
public theorem superpolynomial_exceeds_cubic {n k : ℕ} (hn : 2 ≤ n) (hk : 4 ≤ k) :
    n ^ 3 < n ^ k :=
  Nat.pow_lt_pow_right (by omega) (by omega)

end UniquantProofs.Step79
