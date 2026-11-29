module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic

@[expose] public section

set_option linter.style.header false
namespace Uniquant.OptimalityProofs

/-- **Optimality 1: Primality of the two UNIQUANT moduli 13 und 23** -/
theorem moduli_13_23_prime :
    Nat.Prime 13 ∧ Nat.Prime 23 := by
  constructor <;> decide

/-- **Optimality 2: Coprimality and least common multiple 299** -/
theorem coprime_and_lcm_299 :
    Nat.Coprime 13 23 ∧ Nat.lcm 13 23 = 299 := by
  constructor <;> decide

/-- **Minimality of the lattice denominator 299 (Unmöglichkeit eines kleineren Nenners)** -/
theorem no_smaller_common_denominator (m : ℕ) (hm0 : 0 < m)
    (h13 : 13 ∣ m) (h23 : 23 ∣ m) : 299 ≤ m := by
  have hlcm : Nat.lcm 13 23 ∣ m := Nat.lcm_dvd h13 h23
  rw [coprime_and_lcm_299.2] at hlcm
  exact Nat.le_of_dvd hm0 hlcm

/-- **Exact boundary point count for the 35-class lattice** -/
theorem lattice_boundary_counts :
    13 + 23 - 1 = 35 ∧ 13 + 23 = 36 := by
  decide

end Uniquant.OptimalityProofs
