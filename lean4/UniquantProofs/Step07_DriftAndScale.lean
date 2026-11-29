module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic

@[expose] public section

set_option linter.style.header false
namespace Uniquant.DriftAndScale

/-- **Drift in Bezugssystemen (Coriolis- und Zentrifugal-Scheinterme)**
Bewegt sich ein Punkt kräftefrei im Inertialsystem (x(t) = x₀ + vx·t, y(t) = y₀ + vy·t),
so liefert die zweite Ableitung der rotierten Koordinate
X(t) = (x₀ + vx·t) cos(ωt) - (y₀ + vy·t) sin(ωt)
exakt die Summe aus Coriolis-Term (-2ω(vx sin(ωt) + vy cos(ωt)))
und Zentrifugal-Term (-ω² X(t)). -/
theorem rotating_frame_second_deriv (x₀ y₀ vx vy ω t : ℝ) :
    HasDerivAt
      (fun s => (vx * Real.cos (ω * s) - vy * Real.sin (ω * s)) -
        ω * ((x₀ + vx * s) * Real.sin (ω * s) + (y₀ + vy * s) * Real.cos (ω * s)))
      (-2 * ω * (vx * Real.sin (ω * t) + vy * Real.cos (ω * t)) -
        ω ^ 2 * ((x₀ + vx * t) * Real.cos (ω * t) - (y₀ + vy * t) * Real.sin (ω * t))) t := by
  have ht : HasDerivAt (fun s => ω * s) ω t := by
    have h := (hasDerivAt_id t).const_mul ω
    rw [mul_one] at h; exact h
  have hc : HasDerivAt (fun s => Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t :=
    (Real.hasDerivAt_cos (ω * t)).comp t ht
  have hs : HasDerivAt (fun s => Real.sin (ω * s)) (Real.cos (ω * t) * ω) t :=
    (Real.hasDerivAt_sin (ω * t)).comp t ht
  have hx : HasDerivAt (fun s => x₀ + vx * s) vx t := by
    have h := (hasDerivAt_const t x₀).add ((hasDerivAt_id t).const_mul vx)
    rw [zero_add, mul_one] at h; exact h
  have hy : HasDerivAt (fun s => y₀ + vy * s) vy t := by
    have h := (hasDerivAt_const t y₀).add ((hasDerivAt_id t).const_mul vy)
    rw [zero_add, mul_one] at h; exact h
  have h_part1 : HasDerivAt (fun s => vx * Real.cos (ω * s) - vy * Real.sin (ω * s))
      (vx * (-Real.sin (ω * t) * ω) - vy * (Real.cos (ω * t) * ω)) t :=
    (hc.const_mul vx).sub (hs.const_mul vy)
  have h_part2 : HasDerivAt
      (fun s => ω * ((x₀ + vx * s) * Real.sin (ω * s) + (y₀ + vy * s) * Real.cos (ω * s)))
      (ω * ((vx * Real.sin (ω * t) + (x₀ + vx * t) * (Real.cos (ω * t) * ω)) +
            (vy * Real.cos (ω * t) + (y₀ + vy * t) * (-Real.sin (ω * t) * ω)))) t :=
    ((hx.mul hs).add (hy.mul hc)).const_mul ω
  convert h_part1.sub h_part2 using 1
  ring

/-- **23er-Skalenleiter-Invarianz (UNI-Formelsammlung Skalenleiter)**
Unter einer diskreten Skalenstufe 23^k bleiben Geschwindigkeiten v = L/T
und die Reynolds-Zahl Re = (v * L) / ν (bei ν' = 23^k * ν) exakt invariant. -/
theorem scale_ladder_reynolds_invariance (L T ν : ℝ) (k : ℤ)
    (hT : T ≠ 0) (hν : ν ≠ 0) :
    let s : ℝ := (23 : ℝ) ^ k
    let L' := s * L
    let T' := s * T
    let ν' := s * ν
    let v := L / T
    let v' := L' / T'
    v' = v ∧ (v' * L') / ν' = (v * L) / ν := by
  dsimp only
  have hs : (23 : ℝ) ^ k ≠ 0 := zpow_ne_zero k (by norm_num)
  refine ⟨?_, ?_⟩
  · field_simp [hs, hT]
  · field_simp [hs, hT, hν]

end Uniquant.DriftAndScale
