/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step178_HistoricalCyclesQuantSynchronization

namespace UniquantProofs.Step179

public theorem hebrew_molad_quant_exact :
    24 * 1080 = 25920 /\
    10 * 1012 * 45 = 3 * 75 * 2024 /\
    765433 * 2024 = 1549236392 /\
    1165824 * 25920 = 2024 * 14929920 := by
  decide

public theorem metonic_235_molad_exact :
    235 * 1549236392 = 5 * 72814110424 /\
    235 * 765433 = 179876755 := by
  decide

end UniquantProofs.Step179
