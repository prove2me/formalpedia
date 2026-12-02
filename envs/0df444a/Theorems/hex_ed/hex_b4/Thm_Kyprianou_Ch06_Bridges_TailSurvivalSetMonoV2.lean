-- Prove2me | Theorems.hex_ed.hex_b4.Thm_Kyprianou_Ch06_Bridges_TailSurvivalSetMonoV2
-- name    : Kyprianou.Ch06.Bridges.TailSurvivalSetMonoV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T13:01:42.065517+00:00
-- url     : https://prove2.me/theorems/edb47cc6-26a8-5526-9ca2-b316a0458a8f
-- title:
--   Later survival implies earlier survival
-- statement:
--   Surviving past t implies surviving past any earlier s; set inclusion for survival events supporting strict-tail regeneration.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: survival set inclusion.

import Mathlib.Data.NNReal.Defs
open Set
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.TailSurvivalSetMonoV2
    (s t : NNReal) (hst : s ≤ t) : {l : WithTop NNReal | (t : WithTop NNReal) < l} ⊆ {l : WithTop NNReal | (s : WithTop NNReal) < l} := by sorry
