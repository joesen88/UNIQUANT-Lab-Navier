module
public import UniquantProofs.Step261_GravitationalWaveQuadrupolePower
import Mathlib.Tactic.Linarith
namespace UniquantProofs.Step262
public theorem bec_macroscopic_condensate_positive {nTotal nExcited : Int} (hbec : nExcited < nTotal) : 0 < nTotal - nExcited := by linarith
end UniquantProofs.Step262
