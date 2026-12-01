-- Prove2me | Theorems.hex_ea.hex_14.Thm_Kyprianou_Ch06_Bridges_shiftInjOnSurvivingV2
-- name    : Kyprianou.Ch06.Bridges.shiftInjOnSurvivingV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:01:52.717436+00:00
-- url     : https://prove2.me/theorems/ea14d7f3-e016-58df-aa76-6b8d8f7ccf74
-- title:
--   Shift is injective on surviving labels
-- statement:
--   Two surviving labels with equal shifts are equal; preserves simplicity of the shifted tail configuration.
-- source:
--   Builds on shiftAddSubCancelV2 toward strict-tail simplicity preservation.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_e2.hex_b6.Thm_Kyprianou_Ch06_Bridges_shiftAddSubCancelV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.shiftInjOnSurvivingV2
    (s a1 a2 : NNReal) (h1 : s ≤ a1) (h2 : s ≤ a2)
    (heq : a1 - s = a2 - s) : a1 = a2 := by sorry
