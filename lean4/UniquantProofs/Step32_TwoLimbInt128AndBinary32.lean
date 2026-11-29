module

public import Mathlib.Tactic

@[expose] public section

set_option linter.style.header false
namespace Uniquant.TwoLimbInt128AndBinary32

/-- **Two-limb reconstruction of a 128-bit numerator (`elbe_qnorm_ratio`)**
Für `hi : ℤ` und `0 ≤ lo < 2^64` ist `n = hi * 2^64 + lo` eindeutig umkehrbar. -/
theorem two_limb_int128_roundtrip (hi lo : ℤ) (hlo0 : 0 ≤ lo) (hlo1 : lo < 2 ^ 64) :
    (hi * 2 ^ 64 + lo) / 2 ^ 64 = hi ∧ (hi * 2 ^ 64 + lo) % 2 ^ 64 = lo := by
  omega

/-- **256-bit schoolbook multiplication (`u256_mul` in `elbe_v5_core.h`)** -/
theorem u256_schoolbook_mul_exact (a₀ a₁ b₀ b₁ : ℤ) :
    (a₁ * 2 ^ 64 + a₀) * (b₁ * 2 ^ 64 + b₀) =
      a₀ * b₀ + (a₀ * b₁ + a₁ * b₀) * 2 ^ 64 + (a₁ * b₁) * 2 ^ 128 := by
  ring

/-- **IEEE-754 `binary32`-Exponenten-Sicherheit (`f32_i128` in `elbe_v5_core.h`)** -/
theorem f32_i128_exponent_no_overflow (L : ℤ) (hL0 : 63 ≤ L) (hL1 : L ≤ 128) :
    let s := L - 62
    1 ≤ 127 + s ∧ 127 + s ≤ 254 := by
  dsimp only
  omega

end Uniquant.TwoLimbInt128AndBinary32
