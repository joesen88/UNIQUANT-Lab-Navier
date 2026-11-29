module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic

@[expose] public section

set_option linter.style.header false
namespace Uniquant.SpectralCounterexamples

theorem weighted_norm_conservation (x y : ℝ → ℝ) (w ω t : ℝ)
    (hx : HasDerivAt x (ω * y t) t)
    (hy : HasDerivAt y (-ω * x t) t) :
    HasDerivAt (fun s => w * (x s ^ 2 + y s ^ 2)) 0 t := by
  have hx2 : HasDerivAt (fun s => x s ^ 2) (2 * x t * (ω * y t)) t := by
    convert hx.pow 2 using 1; norm_num
  have hy2 : HasDerivAt (fun s => y s ^ 2) (2 * y t * (-ω * x t)) t := by
    convert hy.pow 2 using 1; norm_num
  convert (hx2.add hy2).const_mul w using 1
  ring

theorem unbounded_gradient_energy (C : ℝ) :
    ∃ n : ℕ, C < (n : ℝ) ^ 2 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max C 1)
  refine ⟨n, ?_⟩
  have h1 : 1 < (n : ℝ) := lt_of_le_of_lt (le_max_right C 1) hn
  have hC : C < (n : ℝ) := lt_of_le_of_lt (le_max_left C 1) hn
  nlinarith

theorem spectral_gap_vanishes (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, 0 < (1 : ℝ) / ((n : ℝ) + 1) ∧ (1 : ℝ) / ((n : ℝ) + 1) < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  refine ⟨n, by positivity, ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  have h1 : 1 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
  nlinarith

end Uniquant.SpectralCounterexamples
