-- Prove2me | Theorems.hex_eb.hex_9a.Thm_Kyprianou_Ch06_stablePositiveLaplaceMarginalScaling
-- name    : Kyprianou.Ch06.stablePositiveLaplaceMarginalScaling
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T23:25:20.849389+00:00
-- url     : https://prove2.me/theorems/eb9a3ee6-5c14-5cfc-9b60-b094fe066c9e
-- title:
--   Positive stable Laplace exponent determines the scaled unit-time marginal
-- statement:
--   Positive stable Laplace exponent determines the scaled unit-time marginal
-- source:
--   Kyprianou (2006), Exercise 6.6, p.176 and solution p.332; stable scaling and positivity parameter.

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem stablePositiveLaplaceMarginalScaling
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (alpha : Real)
    (hAlpha : 1 < alpha ∧ alpha < 2)
    (hX : IsRealLevyProcess P X)
    (hStable : ∀ (t : NNReal) (lambda : Real), 0 ≤ lambda →
      (∫ omega,
        Real.exp (lambda * X t omega) ∂P) =
        Real.exp ((t : Real) * (lambda ^ alpha))) :
    ∀ t : NNReal, 0 < t →
      P.map (X t) = P.map (fun w => ((t : Real) ^ (1 / alpha)) * X 1 w) := by
  sorry
end Kyprianou.Ch06
