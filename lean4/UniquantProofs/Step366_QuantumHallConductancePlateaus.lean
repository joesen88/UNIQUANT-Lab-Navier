module
public import UniquantProofs.Step365_SolidStateAndQuantumOpticsCapstone
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step366
public theorem quantum_hall_plateau_step (nu eSq h : Int) : ((nu + 1) * eSq) * h - (nu * eSq) * h = eSq * h := by ring
end UniquantProofs.Step366
