module
public import UniquantProofs.Step254_EinsteinBrownianMeanSquareDiffusion
namespace UniquantProofs.Step255
public theorem einstein_1905_annus_mirabilis_synthesis {g b e pc c u v hNu workFn x1 x2 d t1 t2 : Int} (hhyp : g ^ 2 - b ^ 2 = 1) (hc : 0 < c) (hu : u ^ 2 < c ^ 2) (hv : v ^ 2 < c ^ 2) (hw : workFn < hNu) (h1 : x1 = 2 * d * t1) (h2 : x2 = 2 * d * t2) (ht : t2 = 2 * t1) : (g * e - b * pc) ^ 2 - (g * pc - b * e) ^ 2 = e ^ 2 - pc ^ 2 /\ (c ^ 2 * (u + v)) ^ 2 < (c * (c ^ 2 + u * v)) ^ 2 /\ 0 < hNu - workFn /\ x2 = 2 * x1 := ⟨UniquantProofs.Step251.einstein_energy_momentum_invariant hhyp e pc, UniquantProofs.Step252.einstein_subluminal_velocity_addition hc hu hv, UniquantProofs.Step253.photoelectric_emission_threshold hw, UniquantProofs.Step254.brownian_double_time_variance h1 h2 ht⟩
#print axioms einstein_1905_annus_mirabilis_synthesis
end UniquantProofs.Step255
