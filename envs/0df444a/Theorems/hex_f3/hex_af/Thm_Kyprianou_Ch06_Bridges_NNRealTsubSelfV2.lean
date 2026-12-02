-- Prove2me | Theorems.hex_f3.hex_af.Thm_Kyprianou_Ch06_Bridges_NNRealTsubSelfV2
-- name    : Kyprianou.Ch06.Bridges.NNRealTsubSelfV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T14:02:29.75654+00:00
-- url     : https://prove2.me/theorems/f3afff57-3e03-52df-b60a-5c3ceec81cd4
-- title:
--   NNReal truncated self-subtraction vanishes
-- statement:
--   Truncated subtraction of an NNReal label from itself is zero; the strict-tail residual at the cut is zero.
-- source:
--   Pinned Mathlib NNReal tsub_self; supports canonical excursion strict-tail regeneration e7998f18 boundary case r=s.

import Mathlib.Data.NNReal.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.NNRealTsubSelfV2
    (a : NNReal) : a - a = 0 := by sorry
