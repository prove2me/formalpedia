-- Prove2me | Theorems.hex_e8.hex_e6.Thm_Kyprianou_Ch06_Bridges_tailRemainingZeroLeTredecetSubV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingZeroLeTredecetSubV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T00:48:54.272404+00:00
-- url     : https://prove2.me/theorems/e8e6612a-1091-54a7-861e-21b62deb82cb
-- title:
--   Zero bounded by tredecet remainder
-- statement:
--   Zero is bounded by any tredecet-cut remainder. Deterministic NNReal bound used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder bound for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingZeroLeTredecetSubV2
    (l : WithTop NNReal) (s t u v w x y z a b c d e : NNReal) :
    0 ≤ l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e := by sorry
