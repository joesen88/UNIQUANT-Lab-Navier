/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step221_EllipticCurveWeierstrassAndNegation
public import Mathlib.Tactic.LinearCombination

namespace UniquantProofs.Step222

public theorem chord_collinearity_slope_identity {a b x1 y1 x2 y2 : Rat}
    (h1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b)
    (h2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b) :
    (y2 - y1) * (y2 + y1) = (x2 - x1) * (x2 ^ 2 + x1 * x2 + x1 ^ 2 + a) := by
  linear_combination h2 - h1

public theorem tangent_doubling_slope_identity {a b x y : Rat}
    (h : y ^ 2 = x ^ 3 + a * x + b) :
    (2 * y) * y = 2 * (x ^ 3 + a * x + b) := by
  linear_combination 2 * h

end UniquantProofs.Step222
