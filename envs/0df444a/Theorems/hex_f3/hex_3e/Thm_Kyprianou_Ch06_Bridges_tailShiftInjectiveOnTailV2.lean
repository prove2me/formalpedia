-- Prove2me | Theorems.hex_f3.hex_3e.Thm_Kyprianou_Ch06_Bridges_tailShiftInjectiveOnTailV2
-- name    : Kyprianou.Ch06.Bridges.tailShiftInjectiveOnTailV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T09:47:10.626633+00:00
-- url     : https://prove2.me/theorems/f33ee81d-0cf9-56eb-b261-4a314eb79992
-- title:
--   Tail shift is injective above the cut
-- statement:
--   Distinct labels strictly above the cut stay distinct after shifting down by s.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: injectivity of the tail shift supports counting and measurability of the shifted tail.

import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Set.Basic
open Set
open scoped NNReal
noncomputable section

theorem Kyprianou.Ch06.Bridges.tailShiftInjectiveOnTailV2
    (s : NNReal) :
    Set.InjOn (fun a : NNReal × Nat => (a.1 - s, a.2)) {a | s < a.1} := by sorry
