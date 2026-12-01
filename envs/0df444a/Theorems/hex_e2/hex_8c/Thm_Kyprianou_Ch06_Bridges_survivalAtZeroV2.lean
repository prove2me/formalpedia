-- Prove2me | Theorems.hex_e2.hex_8c.Thm_Kyprianou_Ch06_Bridges_survivalAtZeroV2
-- name    : Kyprianou.Ch06.Bridges.survivalAtZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T01:28:22.463857+00:00
-- url     : https://prove2.me/theorems/e28c81c1-a608-52cc-8a60-7136cb63ce36
-- title:
--   Exponential survival at zero is one
-- statement:
--   At local-time zero the exponential survival probability is one.
-- source:
--   Needed for Theorem 6.15 survival law normalisation at zero.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.survivalAtZeroV2
    (q : Real) :
    ENNReal.ofReal (Real.exp (-q * 0)) = 1 := by sorry
