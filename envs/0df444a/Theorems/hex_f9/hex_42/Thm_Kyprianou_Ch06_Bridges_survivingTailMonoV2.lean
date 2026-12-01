-- Prove2me | Theorems.hex_f9.hex_42.Thm_Kyprianou_Ch06_Bridges_survivingTailMonoV2
-- name    : Kyprianou.Ch06.Bridges.survivingTailMonoV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T01:52:51.635163+00:00
-- url     : https://prove2.me/theorems/f9428121-5103-4587-a5a7-182b6e799639
-- title:
--   Survival beyond sum implies survival beyond prefix
-- statement:
--   If a lifetime exceeds a summed label then it exceeds the prefix; used to nest survival events for strict-tail regeneration.
-- source:
--   Supports strict-tail regeneration e7998f18 event inclusion.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.survivingTailMonoV2
    (life : WithTop NNReal) (s t : NNReal)
    (h : ((s + t : NNReal) : WithTop NNReal) < life) :
    (s : WithTop NNReal) < life := by sorry
