-- Prove2me | Theorems.hex_f3.hex_2c.Thm_Kyprianou_Ch06_Bridges_tailRemainingDecetSubAddZeroV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingDecetSubAddZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T00:39:09.852588+00:00
-- url     : https://prove2.me/theorems/f32ca7b3-bddb-5b50-a45d-a1c7555768ff
-- title:
--   Decet remainder plus zero is remainder
-- statement:
--   Adding zero after a decet cut restores the remainder. Deterministic NNReal identity used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder identity for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingDecetSubAddZeroV2
    (l : WithTop NNReal) (s t u v w x y z a b : NNReal) :
    l.untopD 0 - s - t - u - v - w - x - y - z - a - b + 0 = l.untopD 0 - s - t - u - v - w - x - y - z - a - b := by sorry
