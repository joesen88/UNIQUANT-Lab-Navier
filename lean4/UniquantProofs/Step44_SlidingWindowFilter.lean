/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

/-!
# Step 44: Sliding-Window Spectral Filter and Mode-299 Recoverability

Formalizes Proposition 2.2 from *Reference, Invariance and Quantized Time*:
for a periodic sliding integral of width `w* = 1 / (2 * K)`, the spectral
transfer magnitude `|h_k(w)| = |sin(π * k * w)| / (π * k)` achieves
`sin(π * K * w*) = 1` and `|h_K(w*)| = 1 / (π * K) > 0` at the lattice
cutoff `K = 299`, resolving the `299`-mode nullspace degeneracy.
-/

namespace UniquantProofs.Step44

noncomputable section

/-- Spectral transfer gain magnitude `|h_k(w)| = |sin(π * k * w)| / (π * k)`
    of a periodic sliding-window integral of width `w`. -/
public def slidingFilterGain (k : ℕ) (w : ℝ) : ℝ :=

  |Real.sin (Real.pi * (k : ℝ) * w)| / (Real.pi * (k : ℝ))

/-- Optimal half-wavelength window width `w*(K) = 1 / (2 * K)`. -/
public def optimalWindowWidth (K : ℕ) : ℝ :=
  1 / (2 * (K : ℝ))

/-- Theorem 1: At `w*(K) = 1 / (2 * K)` for `K > 0`, the transfer gain at
    cutoff mode `K` equals `1 / (π * K)`. -/
public theorem sliding_filter_cutoff_gain {K : ℕ} (hK : 0 < K) :
    slidingFilterGain K (optimalWindowWidth K) = 1 / (Real.pi * (K : ℝ)) := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  unfold slidingFilterGain optimalWindowWidth
  have harg : Real.pi * (K : ℝ) * (1 / (2 * (K : ℝ))) = Real.pi / 2 := by
    field_simp [hKne]
  rw [harg, Real.sin_pi_div_two, abs_one]

/-- Theorem 2: The transfer gain at `K` is strictly positive, proving that
    no nonzero mode at `K` lies in the sliding-window nullspace. -/
public theorem sliding_filter_cutoff_pos {K : ℕ} (hK : 0 < K) :
    0 < slidingFilterGain K (optimalWindowWidth K) := by
  rw [sliding_filter_cutoff_gain hK]
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  exact div_pos one_pos (mul_pos Real.pi_pos hKpos)

/-- Theorem 3: For the UNIQUANT lattice cutoff `K = 299`, the window width
    `w* = 1 / 598` yields exact non-vanishing gain `1 / (299 * π) > 0`. -/
public theorem mode_299_window_recovery :
    optimalWindowWidth 299 = 1 / 598 ∧
    slidingFilterGain 299 (optimalWindowWidth 299) = 1 / (299 * Real.pi) ∧
    0 < slidingFilterGain 299 (optimalWindowWidth 299) := by
  refine ⟨?_, ?_, sliding_filter_cutoff_pos (by norm_num)⟩
  · unfold optimalWindowWidth
    norm_num
  · rw [sliding_filter_cutoff_gain (by norm_num)]
    norm_num
    ring

end

end UniquantProofs.Step44
