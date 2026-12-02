-- Prove2me | Theorems.hex_eb.hex_06.Thm_Kyprianou_Ch06_Bridges_tailRemainingSubAddCancelOfLeV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingSubAddCancelOfLeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T23:27:58.964674+00:00
-- url     : https://prove2.me/theorems/eb06c473-1d58-5d1f-ba75-3cc8fc0ba239
-- title:
--   Remainder subtraction cancels under bound
-- statement:
--   Removing a cut within the surviving total and adding it back restores the remainder. Deterministic NNReal bound used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder cancel bound for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingSubAddCancelOfLeV2
    (l : WithTop NNReal) (s t : NNReal) (h : t ≤ l.untopD 0 - s) :
    l.untopD 0 - s - t + t = l.untopD 0 - s := by sorry
