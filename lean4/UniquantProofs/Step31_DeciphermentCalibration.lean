module

public import Mathlib.Tactic

@[expose] public section

set_option linter.style.header false
namespace Uniquant.DeciphermentCalibration

/-- **Minimal hitting set of the 10x11 prediction matrix (`Calibrate Before You Decipher`, Table 2)**
Bitmasken der widersprochenen Tests (`0`-Einträge über `A..K` = Bits `0..10`) für `H1..H9`.
Die beiden 6er-Mengen `{A,D,H,I,J,K}` (`1929`) und `{A,E,H,I,J,K}` (`1937`) treffen jede Alternative. -/
theorem six_tests_refute_all_nine_alternatives :
    let alts : List Nat := 3 :: 265 :: 7 :: 33 :: 24 :: 128 :: 256 :: 512 :: 1024 :: []
    (alts.all (fun m => (m &&& 1929) ≠ 0)) = true ∧
    (alts.all (fun m => (m &&& 1937) ≠ 0)) = true := by
  decide

/-- **Linear A fraction signs: common denominator 120 (`Section 6`)**
Der Hauptnenner `120` teilt sämtliche 12 Standardbrüche des Linear-A-Kernsystems. -/
theorem linear_a_common_denominator_120 :
    let denoms : List Nat := 2 :: 3 :: 4 :: 5 :: 6 :: 8 :: 10 :: 12 :: 20 :: 30 :: 40 :: 60 :: []
    (denoms.all (fun d => 120 % d == 0)) = true := by
  decide

end Uniquant.DeciphermentCalibration
