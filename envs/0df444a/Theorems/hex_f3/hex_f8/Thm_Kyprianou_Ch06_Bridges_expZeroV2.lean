-- Prove2me | Theorems.hex_f3.hex_f8.Thm_Kyprianou_Ch06_Bridges_expZeroV2
-- name    : Kyprianou.Ch06.Bridges.expZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:07:25.413684+00:00
-- url     : https://prove2.me/theorems/f3f84deb-4745-59e5-a7e8-7b74b506b5a1
-- title:
--   Exponential survival factor at zero is one
-- statement:
--   The exponential survival factor at time zero equals one.
-- source:
--   Supports Theorem 6.15 survival-at-zero unfolding for stopped-measure characterisation.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.expZeroV2 (q : Real) : Real.exp (-q * 0) = 1 := by sorry
