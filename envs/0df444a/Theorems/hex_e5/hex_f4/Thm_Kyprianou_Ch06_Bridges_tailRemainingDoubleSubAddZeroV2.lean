-- Prove2me | Theorems.hex_e5.hex_f4.Thm_Kyprianou_Ch06_Bridges_tailRemainingDoubleSubAddZeroV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingDoubleSubAddZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T23:44:44.65632+00:00
-- url     : https://prove2.me/theorems/e5f4c5d6-6128-5dbb-b2b1-ef2e43346f46
-- title:
--   Double remainder plus zero is remainder
-- statement:
--   Adding zero after a double cut restores the double-cut remainder. Deterministic NNReal identity used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder identity for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingDoubleSubAddZeroV2
    (l : WithTop NNReal) (s t : NNReal) :
    l.untopD 0 - s - t + 0 = l.untopD 0 - s - t := by sorry
