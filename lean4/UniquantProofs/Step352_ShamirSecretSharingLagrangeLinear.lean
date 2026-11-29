module
public import UniquantProofs.Step351_DiffieHellmanExponentSymmetry
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step352
public theorem shamir_2of2_secret_recovery (secret slope : Int) : 2 * (secret + slope * 1) - (secret + slope * 2) = secret := by ring
end UniquantProofs.Step352
