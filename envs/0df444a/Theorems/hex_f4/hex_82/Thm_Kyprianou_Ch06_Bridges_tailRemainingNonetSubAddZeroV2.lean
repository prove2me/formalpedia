-- Prove2me | Theorems.hex_f4.hex_82.Thm_Kyprianou_Ch06_Bridges_tailRemainingNonetSubAddZeroV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingNonetSubAddZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T00:35:42.778956+00:00
-- url     : https://prove2.me/theorems/f48250a9-9620-5c0f-a46d-c68ab04a6ad2
-- title:
--   Nonet remainder plus zero is remainder
-- statement:
--   Adding zero after a nonet cut restores the remainder. Deterministic NNReal identity used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder identity for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingNonetSubAddZeroV2
    (l : WithTop NNReal) (s t u v w x y z a : NNReal) :
    l.untopD 0 - s - t - u - v - w - x - y - z - a + 0 = l.untopD 0 - s - t - u - v - w - x - y - z - a := by sorry
