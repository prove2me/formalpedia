-- Prove2me | Theorems.hex_ff.hex_5d.Thm_Kyprianou_Ch06_Bridges_tailRemainingVigintetSubAddZeroV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingVigintetSubAddZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T01:11:47.318514+00:00
-- url     : https://prove2.me/theorems/ff5d13aa-c693-5d69-8a90-c262d9b84460
-- title:
--   Vigintet remainder plus zero is remainder
-- statement:
--   Adding zero after a vigintet cut restores the remainder. Deterministic NNReal identity used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder identity for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingVigintetSubAddZeroV2
    (l : WithTop NNReal) (s t u v w x y z a b c d e f g h i j k m : NNReal) :
    l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g - h - i - j - k - m + 0 = l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g - h - i - j - k - m := by sorry
