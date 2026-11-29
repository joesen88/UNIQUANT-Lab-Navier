module

public import UniquantProofs.Step01_TimeCore
public import UniquantProofs.Step02_LunarAxis
public import Mathlib.Tactic

@[expose] public section

set_option linter.style.header false
namespace Uniquant.VerifiedExecutable

open Uniquant.TimeCore Uniquant.LunarAxis

def addr_rat (t : ℚ) : ℤ :=
  ⌊t * (1012 : ℚ) / (75 : ℚ) + 1 / 2⌋

theorem addr_rat_matches_real (t : ℚ) :
    (addr_rat t : ℝ) = (addr (t : ℝ) : ℝ) := by
  unfold addr_rat addr q
  have h : ((t * (1012 : ℚ) / (75 : ℚ) + 1 / 2 : ℚ) : ℝ) =
      (t : ℝ) / (75 / 1012) + 1 / 2 := by push_cast; ring
  rw [← h, Rat.floor_cast]

def runCli (args : List String) : IO Unit := do
  IO.println "UNIQUANT Verified Engine (Lean 4 Kernel Certified)"
  IO.println s!"Quantum q = 75/1012 s | Anchor period = {d_anchor} years"
  IO.println s!"Great Chart tau(529) = {tau_rat 529} q"
  IO.println s!"First Lunation nu(1)-nu(0) = {nu_rat 1 - nu_rat 0} q"
  match args with
  | [nStr] =>
    match nStr.toInt? with
    | some n => IO.println s!"tau({n}) = {tau_rat n} q"
    | none   => IO.println s!"Unknown argument: {nStr}"
  | _ => IO.println "Usage: lake exe uniquant-cli [anchor_year_n]"

end Uniquant.VerifiedExecutable

def main (args : List String) : IO Unit :=
  Uniquant.VerifiedExecutable.runCli args
