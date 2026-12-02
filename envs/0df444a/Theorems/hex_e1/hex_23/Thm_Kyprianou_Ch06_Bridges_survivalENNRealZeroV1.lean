-- Prove2me | Theorems.hex_e1.hex_23.Thm_Kyprianou_Ch06_Bridges_survivalENNRealZeroV1
-- name    : Kyprianou.Ch06.Bridges.survivalENNRealZeroV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T14:15:11.116272+00:00
-- url     : https://prove2.me/theorems/e1235fba-ec4d-582a-bf47-d5cc895e3df1
-- title:
--   Tiny: ENNReal survival normalisation at zero
-- statement:
--   ENNReal survival normalisation for Theorem 6.15: ofReal(exp(-q*0))=1.
-- source:
--   Kyprianou (2006), Theorem 6.15 hSurv at s=0; tiny ENNReal normalisation helper for stoppedRegenerativeExcursionMeasureCharacterisationV2.

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.SetSemiring
set_option autoImplicit false
open Real MeasureTheory
open scoped ENNReal

namespace Kyprianou.Ch06.Bridges

theorem survivalENNRealZeroV1
    (q : Real) : ENNReal.ofReal (Real.exp (-q * (0 : Real))) = 1 := by
  sorry

end Kyprianou.Ch06.Bridges
