module
public import UniquantProofs.Step354_PolynomialHashRollingCollisionGuard
namespace UniquantProofs.Step355
public theorem crypto_modular_arithmetic_capstone (g secret slope a1 a0 c1 c0 b : Int) (ea eb : Nat) : (g ^ ea) ^ eb = (g ^ eb) ^ ea /\ 2 * (secret + slope * 1) - (secret + slope * 2) = secret /\ (((Nat.factorial 6 : Int) + 1) % 7 = 0 /\ ((Nat.factorial 10 : Int) + 1) % 11 = 0) /\ (a1 * b + a0) - (c1 * b + c0) = (a1 - c1) * b + (a0 - c0) := ⟨UniquantProofs.Step351.diffie_hellman_shared_secret g ea eb, UniquantProofs.Step352.shamir_2of2_secret_recovery secret slope, UniquantProofs.Step353.wilson_prime_7_and_11_cert, UniquantProofs.Step354.rolling_hash_base_difference a1 a0 c1 c0 b⟩
#print axioms crypto_modular_arithmetic_capstone
end UniquantProofs.Step355
