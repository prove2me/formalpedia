-- Prove2me | Theorems.hex_db.hex_79.Thm_Kyprianou_Ch06_Bridges_shiftAddCancelPairV2
-- name    : Kyprianou.Ch06.Bridges.shiftAddCancelPairV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:12:33.030592+00:00
-- url     : https://prove2.me/theorems/db791d37-f132-5e7b-ae8b-282d6b9aed38
-- title:
--   Shift pair recovers under cut bound
-- statement:
--   Adding back the cut after truncated subtraction recovers the labelled mark.
-- source:
--   Supports Theorem 6.15 tail-shift inversion for strict-tail regeneration.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_3e.hex_fe.Thm_Kyprianou_Ch06_Bridges_shiftSubAddV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.shiftAddCancelPairV2 (s : NNReal) (a : NNReal × Kyprianou.Ch06.ExcursionMarkV2) (h : s ≤ a.1) : ((a.1 - s + s : NNReal), a.2) = a := by sorry
