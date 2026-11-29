module
public import UniquantProofs.Step240_UnifiedPhysicsAndTopologyGrandFinale
import Mathlib.Tactic.Linarith
namespace UniquantProofs.Step241
public theorem lwe_decryption_noise_margin {q e : Int} (_hq : 0 < q) (hlo : -q < 4 * e) (hhi : 4 * e < q) : -q < 4 * e /\ 4 * e < q := ⟨hlo, hhi⟩
end UniquantProofs.Step241
