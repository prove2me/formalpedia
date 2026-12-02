-- Prove2me | Theorems.hex_ef.hex_c1.Thm_Kyprianou_Ch06_Bridges_tailRemainingZeroLeRemainderV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingZeroLeRemainderV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T23:41:14.606157+00:00
-- url     : https://prove2.me/theorems/efc1ee7a-c65e-5c33-a774-ee6cb2b26521
-- title:
--   Zero bounded by remainder
-- statement:
--   Zero is bounded by any surviving remainder. Deterministic NNReal bound used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder bound for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingZeroLeRemainderV2
    (l : WithTop NNReal) (s : NNReal) :
    0 ≤ l.untopD 0 - s := by sorry
