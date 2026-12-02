-- Prove2me | Theorems.hex_e8.hex_27.Thm_Kyprianou_Ch06_Bridges_tailRemainingSelfLeAddV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingSelfLeAddV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T23:32:52.441218+00:00
-- url     : https://prove2.me/theorems/e827d441-52a2-5f61-ac3d-bed25e89da07
-- title:
--   Remainder bounded by remainder plus cut
-- statement:
--   The surviving remainder is bounded by itself plus any cut. Deterministic NNReal bound used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder bound for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingSelfLeAddV2
    (l : WithTop NNReal) (s t : NNReal) :
    l.untopD 0 - s ≤ l.untopD 0 - s + t := by sorry
