module
public import UniquantProofs.Step263_EinsteinLaserStimulatedEmission
import Mathlib.Tactic.Linarith
namespace UniquantProofs.Step264
public theorem friedmann_flat_expansion_positive {eightPiG rho aSq : Int} (hg : 0 < eightPiG) (hr : 0 < rho) (ha : 0 < aSq) : 0 < eightPiG * rho * aSq := by
  have hgr : 0 < eightPiG * rho := by nlinarith
  nlinarith
end UniquantProofs.Step264
