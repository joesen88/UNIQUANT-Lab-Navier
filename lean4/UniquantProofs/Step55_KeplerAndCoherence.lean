/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Step 55: Kepler Orbital Dwell Ratios, First Complex Moment, and Harmonic Coherence

Formalizes three celestial-mechanics and signal-coherence results from
*Zeit-Raum-Zerlegung* (Section 8):
1. From Kepler's area law `dt / dν = r² / h`, the aphelion-to-perihelion
   angular dwell ratio equals `((1 + e) / (1 - e))²` and strictly exceeds `1`
   for every eccentric bound orbit `0 < e < 1`.
2. For `β = e / (1 + s)` with `s² = 1 - e²`, the first complex Fourier moment
   coefficient `(-β) * (1 + s)` simplifies identically to `-e`, directly
   recovering orbital eccentricity `e`.
3. Under diffusive phase broadening `σ² = 2 D t`, the `k`-th harmonic decay
   exponent `k² D t` scales quadratically relative to the fundamental mode.
-/

namespace UniquantProofs.Step55

/-- Aphelion distance `r_max = a * (1 + e)`. -/
public def aphelionRadius (a e : ℚ) : ℚ :=
  a * (1 + e)

/-- Perihelion distance `r_min = a * (1 - e)`. -/
public def perihelionRadius (a e : ℚ) : ℚ :=
  a * (1 - e)

/-- Theorem 1: Angular dwell-time ratio `(r_max² / h) / (r_min² / h)` equals
    `((1 + e) / (1 - e))²` for `a ≠ 0`, `h ≠ 0`, and `e ≠ 1`. -/
public theorem aphelion_perihelion_dwell_ratio {a e h : ℚ}
    (ha : a ≠ 0) (hh : h ≠ 0) (he : 1 - e ≠ 0) :
    (aphelionRadius a e ^ 2 / h) / (perihelionRadius a e ^ 2 / h) =
      ((1 + e) / (1 - e)) ^ 2 := by
  unfold aphelionRadius perihelionRadius
  field_simp [ha, hh, he]

/-- Theorem 2: For any eccentric bound orbit `0 < e < 1`, the aphelion-to-perihelion
    dwell ratio is strictly greater than `1`. -/
public theorem dwell_ratio_gt_one {e : ℚ} (he0 : 0 < e) (he1 : e < 1) :
    1 < ((1 + e) / (1 - e)) ^ 2 := by
  have hden : 0 < 1 - e := sub_pos.mpr he1
  have hgt : 1 < (1 + e) / (1 - e) := by
    rw [lt_div_iff₀ hden]
    linarith
  nlinarith

/-- Theorem 3: Exact Kepler-I complex moment cancellation: for `β = e / (1 + s)`
    with `1 + s ≠ 0`, `(-β) * (1 + s) = -e`. -/
public theorem kepler_first_moment_exact {e s : ℚ} (hs : 1 + s ≠ 0) :
    (-(e / (1 + s))) * (1 + s) = -e := by
  field_simp [hs]

/-- Theorem 4: Harmonic phase-coherence decay exponent `k² * D * t` scales
    quadratically with harmonic index `k` and stays non-negative for `D, t ≥ 0`. -/
public theorem harmonic_coherence_quadratic_scaling (k : ℕ) {D t : ℚ}
    (hD : 0 ≤ D) (ht : 0 ≤ t) :
    0 ≤ (k : ℚ) ^ 2 * D * t ∧
    (k : ℚ) ^ 2 * D * t = (k : ℚ) ^ 2 * (1 ^ 2 * D * t) := by
  refine ⟨by positivity, by ring⟩

end UniquantProofs.Step55
