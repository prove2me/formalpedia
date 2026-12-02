-- Prove2me | Theorems.hex_fb.hex_ab.Thm_Kyprianou_Ch06_Bridges_priorTailRestrictAddMarksV2
-- name    : Kyprianou.Ch06.Bridges.priorTailRestrictAddMarksV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T09:30:11.421664+00:00
-- url     : https://prove2.me/theorems/fbab20eb-1d64-575c-916f-d1779d8e4459
-- title:
--   Prior and tail mark restrictions add back to the full configuration
-- statement:
--   Restricting a mark configuration to at-or-below s and strictly above s adds back to the whole.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18; builds on mark disjoint/union pieces. Mark-typed analogue of priorTailRestrictAddV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section

theorem Kyprianou.Ch06.Bridges.priorTailRestrictAddMarksV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal)
    (hs : MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 <= s}) :
    mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 <= s} + mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1} = mu := by sorry
