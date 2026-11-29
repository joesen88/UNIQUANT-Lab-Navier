module
public import UniquantProofs.Step324_BlackHolePageCurveUnitarity
namespace UniquantProofs.Step325
public theorem black_hole_quantum_thermo_capstone {t1 t2 m1 m2 cH sEnt twoPiRE kT1 kT2 hbar a1 a2 sRad sBH : Int} (h1 : t1 * m1 = cH) (h2 : t2 * m2 = cH) (hm : m2 = 2 * m1) (hb : sEnt <= twoPiRE) (hu1 : kT1 = hbar * a1) (hu2 : kT2 = hbar * a2) (ha : a2 = 2 * a1) (hp : sRad = sBH) : (2 * t2) * m1 = t1 * m1 /\ sEnt - twoPiRE <= 0 /\ kT2 = 2 * kT1 /\ sRad + sBH = 2 * sRad := ⟨UniquantProofs.Step321.hawking_double_mass_half_temp h1 h2 hm, UniquantProofs.Step322.bekenstein_entropy_ceiling hb, UniquantProofs.Step323.unruh_double_accel_double_temp hu1 hu2 ha, UniquantProofs.Step324.page_curve_unitary_symmetry hp⟩
#print axioms black_hole_quantum_thermo_capstone
end UniquantProofs.Step325
