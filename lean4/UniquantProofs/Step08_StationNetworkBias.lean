module

public import Mathlib.Tactic

@[expose] public section

set_option linter.style.header false
namespace Uniquant.StationNetworkBias

/-- **Temperatur-Messfehler: Trend-Bias durch Stationsdrift**
Wenn eine Messreihe y(t) = a + β·t einen wahren linearen Trend β hat,
aber das Stationsnetz eine systematische Drift δ(t) = δ₀ + Δβ·t aufweist,
dann hat die gemessene Reihe ŷ(t) = y(t) + δ(t) exakt den verfälschten Trend β + Δβ. -/
theorem station_drift_trend_bias (a β δ₀ Δβ t : ℝ) :
    (a + β * t) + (δ₀ + Δβ * t) = (a + δ₀) + (β + Δβ) * t := by
  ring

/-- **Stationsnetzfehler: Effektive Stichprobengröße N_eff**
Bei N Stationen mit paarweiser Korrelation ρ > 0 (Design-Effekt 1 + (N - 1)ρ > 1 für N > 1)
ist die effektive Stichprobengröße N_eff = N / (1 + (N - 1)ρ) strikt kleiner als N. -/
theorem effective_sample_size_reduction (N ρ : ℝ) (hN : 1 < N) (hρ : 0 < ρ) :
    N / (1 + (N - 1) * ρ) < N := by
  have h1 : 0 < (N - 1) * ρ := mul_pos (sub_pos.mpr hN) hρ
  have hdenom : 1 < 1 + (N - 1) * ρ := by linarith
  have hpos : 0 < 1 + (N - 1) * ρ := by linarith
  rw [div_lt_iff₀ hpos]
  nlinarith

end Uniquant.StationNetworkBias
