import UniquantProofs.Step406_UniNormEstuaryWave
import UniquantProofs.Step407_JJRasterAndUnimeter
import UniquantProofs.Step408_TwoRateWallAndTeilkante
import UniquantProofs.Step409_TwoRateWallAnd1512Ledger
import UniquantProofs.Step410_GoldsteinKacAndVorlandBalance
import UniquantProofs.Step412_CentralGravityAndConvergingColumns
import UniquantProofs.Step413_GlobalWaterAndOceanReversibility
import UniquantProofs.Step414_WaveDispersionAndPowerFlux
import UniquantProofs.Step415_ThermodynamicsAndCoarseToFine
import UniquantProofs.Step416_D3Q27LatticeAndPhaseNorm
import UniquantProofs.Step417_SubfaceStairAndTidalPotential

namespace UniquantProofs.Step411

theorem uniquant_complete_linear_physics_master (z : ℕ) (Y1 Y2 A0 r d rho g Y0 ap am Q2 Q3 N_D pD pS : ℚ)
    (hY : Y1 + Y2 ≠ 0) (hr : r ≠ 0) :
    (768 : ℕ) * 1518 = 1165824 ∧
    ((13 : ℚ) / 1000) ^ 3 * 1000 * 1000000 = 2197 ∧
    1512 * (z / 1512) + z % 1512 = z ∧
    Y1 * ((Y1 - Y2) / (Y1 + Y2)) ^ 2 + Y2 * (2 * Y1 / (Y1 + Y2)) ^ 2 = Y1 ∧
    A0 * ((r - d) / r) ^ 2 = A0 * (1 - 2 * d / r + (d / r) ^ 2) ∧
    rho * g * (ap + am) * (Y0 * (ap - am)) = rho * g * Y0 * (ap ^ 2 - am ^ 2) ∧
    Q3 + (Q3 - Q2) / 3 = (4 * Q3 - Q2) / 3 ∧
    1 * 64 + 6 * 16 + 12 * 4 + 8 * 1 = (216 : ℕ) ∧
    N_D * pD - N_D * (pD - pS) = N_D * pS := by
  refine ⟨Step407.solar_day_and_ut_exact.1, Step407.water_density_and_cm_exact.1,
          (Step409.ledger_1512_step_invariant z).1,
          Step410.goldstein_kac_interface_energy Y1 Y2 hY,
          Step412.converging_column_area_contraction A0 r d hr,
          Step414.wave_net_power_flux_identity rho g Y0 ap am,
          Step415.richardson_second_order_extrapolation Q2 Q3,
          Step416.d3q27_weights_sum_216,
          Step417.subface_flat_surface_equilibrium N_D pD pS⟩

end UniquantProofs.Step411
