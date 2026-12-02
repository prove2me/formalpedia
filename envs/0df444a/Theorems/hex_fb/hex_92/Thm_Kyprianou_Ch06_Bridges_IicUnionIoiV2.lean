-- Prove2me | Theorems.hex_fb.hex_92.Thm_Kyprianou_Ch06_Bridges_IicUnionIoiV2
-- name    : Kyprianou.Ch06.Bridges.IicUnionIoiV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T12:00:22.004417+00:00
-- url     : https://prove2.me/theorems/fb922bd2-47d8-5cf4-a0c4-32625bcdfd99
-- title:
--   Prior and tail NNReal sets cover everything
-- statement:
--   For a fixed local-time level every NNReal label is either prior (r ≤ s) or strict tail (s < r). Supports the strict cut in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut cover for e7998f18.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.IicUnionIoiV2
    (s : NNReal) :
    {a : NNReal | a ≤ s} ∪ {a : NNReal | s < a} = Set.univ := by sorry
