module
public import UniquantProofs.Step285_SuperconductivityAndGameTheorySynthesis
import Mathlib.Tactic.Linarith
namespace UniquantProofs.Step286
public theorem shannon_reliable_rate_margin {rate cap : Int} (hcap : rate < cap) : 0 < cap - rate := by linarith
end UniquantProofs.Step286
