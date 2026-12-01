-- Prove2me | Theorems.hex_f4.hex_e4.Thm_Kyprianou_Ch06_Bridges_excursionSurvivalPositiveV1
-- name    : Kyprianou.Ch06.Bridges.excursionSurvivalPositiveV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:31:11.530357+00:00
-- url     : https://prove2.me/theorems/f4e428cb-9175-521a-8123-fa053c9ce235
-- title:
--   Exponential survival term is strictly positive
-- statement:
--   The exponential survival factor exp(-q s) is strictly positive as an ENNReal, for any real rate q and NNReal label s. This isolates the positivity of the survival law P(s < life) used in the stopped regenerative characterisation.
-- source:
--   Needed for stoppedRegenerativeExcursionMeasureCharacterisationV2 survival law; positivity of ENNReal.ofReal of exp.

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.SetSemiring
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.excursionSurvivalPositiveV1 (q : Real) (s : NNReal) : 0 < ENNReal.ofReal (Real.exp (-q * (s : Real))) := by sorry
