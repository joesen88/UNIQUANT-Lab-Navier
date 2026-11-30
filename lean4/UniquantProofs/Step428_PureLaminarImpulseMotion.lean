import Mathlib

namespace UniquantProofs.Step428

theorem earth_moon_gravity_equilibrium (M_E M_M r_E r_M : ℤ)
    (heq : M_E * r_M ^ 2 = M_M * r_E ^ 2) :
    M_E * r_M ^ 2 - M_M * r_E ^ 2 = 0 := by
  linarith

theorem linear_impulse_particle_motion (m F_earth F_moon x : ℤ) :
    let m' := m + (F_earth + F_moon)
    let x' := x + m'
    x' - x = m + F_earth + F_moon := by
  intro m' x'
  dsimp [x', m']
  ring

theorem laminar_cell_particle_conservation (N1 N2 J : ℤ) :
    (N1 - J) + (N2 + J) = N1 + N2 := by
  ring

end UniquantProofs.Step428
