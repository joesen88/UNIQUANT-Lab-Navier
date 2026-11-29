module
public import UniquantProofs.Step374_MottHubbardCorrelationGap
namespace UniquantProofs.Step375
public theorem phonons_meissner_spintronics_capstone {kS u1 u2 bExt jUp jDown uH wB : Int} (hk : 0 <= kS) (hbal : jUp + jDown = 0) (hmott : wB < uH) : 0 <= kS * (u2 - u1) ^ 2 /\ bExt + (-bExt) = 0 /\ jUp - jDown = 2 * jUp /\ 0 < uH - wB := ⟨UniquantProofs.Step371.phonon_harmonic_chain_nonneg kS u1 u2 hk, UniquantProofs.Step372.meissner_diamagnetic_cancellation bExt, UniquantProofs.Step373.spintronics_pure_spin_current jUp jDown hbal, UniquantProofs.Step374.mott_insulator_gap_positive hmott⟩
#print axioms phonons_meissner_spintronics_capstone
end UniquantProofs.Step375
