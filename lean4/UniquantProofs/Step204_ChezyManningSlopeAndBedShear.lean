
public theorem bed_shear_no_erosion_bound
    {rho g R dZ tau_crit L : Int}
    (hshields : rho * g * R * dZ <= tau_crit * L) :
    0 <= tau_crit * L - rho * g * R * dZ := by
  linarith

end UniquantProofs.Step204
