module
public import UniquantProofs.Step350_350StepMathematicalMasterworksCapstone
namespace UniquantProofs.Step351
public theorem diffie_hellman_shared_secret (g : Int) (a b : Nat) : (g ^ a) ^ b = (g ^ b) ^ a := by rw [← pow_mul, Nat.mul_comm, pow_mul]
end UniquantProofs.Step351
