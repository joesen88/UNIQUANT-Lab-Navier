module
public import UniquantProofs.Step266_EinsteinRosenBridgeThroatMetric
import Mathlib.Tactic.Linarith
namespace UniquantProofs.Step267
public theorem epr_singlet_anticorrelation {sa sb : Int} (hsing : sa + sb = 0) : sb = -sa := by linarith
end UniquantProofs.Step267
