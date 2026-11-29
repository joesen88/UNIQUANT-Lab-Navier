module
public import UniquantProofs.Step244_PhysicsInformedAiProjectionGuard
namespace UniquantProofs.Step245
public theorem applied_systems_crypto_synthesis {q e v0 v1 alpha xSq s i r inf rec z1 z2 mExact : Int} (hq : 0 < q) (hlo : -q < 4 * e) (hhi : 4 * e < q) (hdec : v1 - v0 <= -alpha * xSq) (ha : 0 < alpha) (hx : 0 < xSq) : (-q < 4 * e /\ 4 * e < q) /\ v1 < v0 /\ (s - inf) + (i + inf - rec) + (r + rec) = s + i + r /\ z1 + (z2 + (mExact - (z1 + z2))) = mExact := ⟨UniquantProofs.Step241.lwe_decryption_noise_margin hq hlo hhi, UniquantProofs.Step242.lyapunov_strict_decay hdec ha hx, UniquantProofs.Step243.sir_total_population_invariant s i r inf rec, UniquantProofs.Step244.pinn_exact_mass_projection z1 z2 mExact⟩
#print axioms applied_systems_crypto_synthesis
end UniquantProofs.Step245
