-- Prove2me | Theorems.hex_ee.hex_1b.Thm_Kyprianou_Ch06_Bridges_ProdTailAddRestoreV2
-- name    : Kyprianou.Ch06.Bridges.ProdTailAddRestoreV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T12:59:37.49734+00:00
-- url     : https://prove2.me/theorems/ee1bf779-80e7-54f8-b196-a1d0ca89ea07
-- title:
--   Adding back the cut from the left restores label
-- statement:
--   Adding the cut back from the left restores the original label; left-addition twin supporting tail-shift restoration for strict-tail regeneration.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: left restoration.

import Mathlib.Data.NNReal.Defs
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.ProdTailAddRestoreV2
    (E : Type) (s : NNReal) (a : NNReal × E) (h : s ≤ a.1) : s + (a.1 - s) = a.1 := by sorry
