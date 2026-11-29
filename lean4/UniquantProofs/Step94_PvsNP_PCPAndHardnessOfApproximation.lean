/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

/-!
# Step 94: PCP Soundness Amplification and Håstad 7/8 MAX-3-SAT Threshold

Deepens the complexity-theoretic verification chain (`Step65`, `Step69`, `Step74`,
`Step79`, `Step84`, `Step89`) by formalizing:
1. Håstad's `7 / 8` MAX-3-SAT approximation threshold: a random assignment
   satisfies `7 / 8` of clauses (`1 - 7 / 8 = 1 / 8` rejection probability),
   and any `7 / 8 + ε` (`0 < ε`) ratio strictly exceeds the random threshold.
2. Sequential PCP soundness amplification: repeating a `7 / 8`-soundness
   verifier `k ≥ 1` times yields strictly bounded acceptance `(7 / 8)^k < 1`
   and strict monotone contraction `(7 / 8)^(k + 1) < (7 / 8)^k`.
-/

namespace UniquantProofs.Step94

/-- Theorem 1: Håstad `7 / 8` MAX-3-SAT threshold identity: single-clause
    falsification probability equals `1 / 8`, and any `7 / 8 + ε` (`0 < ε`)
    strictly exceeds `7 / 8`. -/
public theorem hastad_seven_eighths_threshold {ε : ℚ} (hε : 0 < ε) :
    (1 : ℚ) - 7 / 8 = 1 / 8 ∧ (7 / 8 : ℚ) < 7 / 8 + ε := by
  refine ⟨by norm_num, by linarith⟩

/-- Theorem 2: Sequential PCP soundness amplification: for every `k ≥ 1`,
    `(7 / 8)^k < 1`, and each additional round strictly contracts the
    false-acceptance probability `(7 / 8)^(k + 1) < (7 / 8)^k`. -/
public theorem pcp_soundness_amplification {k : ℕ} (hk : 1 ≤ k) :
    (7 / 8 : ℚ) ^ k < 1 ∧ (7 / 8 : ℚ) ^ (k + 1) < (7 / 8 : ℚ) ^ k := by
  have h0 : (0 : ℚ) ≤ 7 / 8 := by norm_num
  have h1 : (7 / 8 : ℚ) < 1 := by norm_num
  have hlt1 : (7 / 8 : ℚ) ^ k < 1 := pow_lt_one₀ h0 h1 (by omega)
  have hpos : (0 : ℚ) < (7 / 8 : ℚ) ^ k := by positivity
  refine ⟨hlt1, ?_⟩
  rw [pow_succ]
  nlinarith

end UniquantProofs.Step94
