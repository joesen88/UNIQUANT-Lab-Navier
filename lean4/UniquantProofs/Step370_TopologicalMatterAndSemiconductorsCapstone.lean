module
public import UniquantProofs.Step369_TopologicalChernBulkBoundary
namespace UniquantProofs.Step370
public theorem topological_matter_semiconductors_capstone {nu eSq h n p niSq nDens tau cL cR : Int} (hm : n * p = niSq) (hni : 0 < niSq) (hn : 0 < n) (hnd : 0 < nDens) (he : 0 < eSq) (ht : 0 < tau) : ((nu + 1) * eSq) * h - (nu * eSq) * h = eSq * h /\ 0 < p /\ 0 < nDens * eSq * tau /\ (cL - cR) + (cR - cL) = 0 := ⟨UniquantProofs.Step366.quantum_hall_plateau_step nu eSq h, UniquantProofs.Step367.semiconductor_doping_balance hm hni hn, UniquantProofs.Step368.drude_conductivity_positive hnd he ht, UniquantProofs.Step369.topological_chern_interface_modes cL cR⟩
#print axioms topological_matter_semiconductors_capstone
end UniquantProofs.Step370
