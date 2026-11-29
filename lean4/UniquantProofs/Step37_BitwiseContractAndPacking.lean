module

public import Mathlib.Tactic

@[expose] public section

set_option linter.style.header false
namespace Uniquant.BitwiseContractAndPacking

theorem v5_contract_shift_identities :
    let E_H := 54; let E_L := 58; let E_V := 88; let E_Q := 96
    let E_M := 89; let E_P := 168; let E_TOL := 50; let DT_SHIFT := 1
    (E_P - E_H - E_M) + (E_L - E_H) = E_P - (E_M + E_L) + 2 * (E_L - E_H) ∧
    DT_SHIFT + E_Q - E_V = 9 ∧
    E_L - E_TOL = 8 := by
  decide

theorem align16_bounds (x : ℤ) (_hx : 0 ≤ x) :
    let aligned := ((x + 15) / 16) * 16
    x ≤ aligned ∧ aligned ≤ x + 15 := by
  dsimp only
  omega

end Uniquant.BitwiseContractAndPacking
