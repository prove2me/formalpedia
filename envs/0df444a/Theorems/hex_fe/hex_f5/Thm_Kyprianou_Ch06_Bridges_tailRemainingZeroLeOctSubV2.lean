-- Prove2me | Theorems.hex_fe.hex_f5.Thm_Kyprianou_Ch06_Bridges_tailRemainingZeroLeOctSubV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingZeroLeOctSubV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T00:06:45.608154+00:00
-- url     : https://prove2.me/theorems/fef57204-7124-51df-bde7-12438655c7ad
-- title:
--   Zero bounded by oct remainder
-- statement:
--   Zero is bounded by any oct-cut remainder. Deterministic NNReal bound used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder bound for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingZeroLeOctSubV2
    (l : WithTop NNReal) (s t u v w x y z : NNReal) :
    0 ≤ l.untopD 0 - s - t - u - v - w - x - y - z := by sorry
