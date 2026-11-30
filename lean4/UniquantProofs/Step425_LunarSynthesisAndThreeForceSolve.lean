import Mathlib
import UniquantProofs.Step421_LunarVectorDecompositionAndOrbit
import UniquantProofs.Step422_MomentumImpulseLocationTransport
import UniquantProofs.Step423_LunarThreeForceIntegerLedger
import UniquantProofs.Step424_ExactRationalPhaseShift

namespace UniquantProofs.Step425

theorem lunar_tidal_differential_and_equilibrium (GM_M a g d K e zeta : ℚ)
    (hg : g ≠ 0) (hd : d ≠ 0) (h_eq : e = (69 / 100) * zeta) :
    ((GM_M * a ^ 2) / (g * d ^ 3)) * (g * d ^ 3) = GM_M * a ^ 2 ∧
    K * (e - (69 / 100) * zeta) = 0 := by
  constructor
  · field_simp [hg, hd]
  · rw [h_eq]; ring

theorem three_lunar_forces_orthogonal_separation (F_hub F_zug F_bahn : ℚ) :
    ((F_hub + F_zug + F_bahn) + (F_hub - F_zug - F_bahn)) / 2 = F_hub ∧
    ((F_hub + F_zug + F_bahn) - (F_hub - F_zug + F_bahn)) / 2 = F_zug ∧
    ((F_hub + F_zug + F_bahn) - (F_hub + F_zug - F_bahn)) / 2 = F_bahn := by
  refine ⟨?_, ?_, ?_⟩ <;> ring

end UniquantProofs.Step425
