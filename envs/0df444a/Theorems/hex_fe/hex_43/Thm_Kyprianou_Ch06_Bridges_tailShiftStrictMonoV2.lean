-- Prove2me | Theorems.hex_fe.hex_43.Thm_Kyprianou_Ch06_Bridges_tailShiftStrictMonoV2
-- name    : Kyprianou.Ch06.Bridges.tailShiftStrictMonoV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T18:14:06.07716+00:00
-- url     : https://prove2.me/theorems/fe435341-ce15-5bad-97d3-6c0535c8800b
-- title:
--   Tail shift preserves strict label order
-- statement:
--   Shifting tail labels by s preserves strict order above s, via truncated-subtraction monotonicity. Supports ordered tail configuration for Theorem 6.15 part 1.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Small order-preservation step for shifted tail labels.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailShiftStrictMonoV2
    (s : NNReal) (a b : NNReal × ExcursionMarkV2)
    (ha : s < a.1) (hab : a.1 < b.1) :
    a.1 - s < b.1 - s := by sorry
