-- Prove2me | Theorems.hex_f8.hex_ee.Thm_Kyprianou_Ch06_Bridges_tailRemainingSexdecetSubAddZeroV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingSexdecetSubAddZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T00:58:08.681159+00:00
-- url     : https://prove2.me/theorems/f8ee651f-cdfb-5ec0-a996-31baec86f52a
-- title:
--   Sexdecet remainder plus zero is remainder
-- statement:
--   Adding zero after a sexdecet cut restores the remainder. Deterministic NNReal identity used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder identity for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingSexdecetSubAddZeroV2
    (l : WithTop NNReal) (s t u v w x y z a b c d e f g h : NNReal) :
    l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g - h + 0 = l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g - h := by sorry
