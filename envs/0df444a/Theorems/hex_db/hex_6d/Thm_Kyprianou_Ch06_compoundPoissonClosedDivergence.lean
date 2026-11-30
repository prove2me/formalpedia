-- Prove2me | Theorems.hex_db.hex_6d.Thm_Kyprianou_Ch06_compoundPoissonClosedDivergence
-- name    : Kyprianou.Ch06.compoundPoissonClosedDivergence
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T15:16:14.873164+00:00
-- url     : https://prove2.me/theorems/db6dc083-6e51-5a87-94bb-017bd21123e4
-- title:
--   Positive lower bound gives closed occupation divergence
-- statement:
--   Bound the closed occupation probability below uniformly on the unit interval and compare with the divergent reciprocal integral.
-- source:
--   Kyprianou (2006), Exercise 6.8, discrete-to-continuous proof

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
open MeasureTheory Set Kyprianou.Ch06
open scoped ENNReal NNReal
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem compoundPoissonClosedDivergence {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (r : NNReal) (hBound : ∀ t : NNReal,
      ENNReal.ofReal (Real.exp (-(r:Real)*(t:Real))) ≤ P {w | X t w=0}) :
    NonnegativeOccupationDiverges P X := by
  sorry
end Kyprianou.Ch06
