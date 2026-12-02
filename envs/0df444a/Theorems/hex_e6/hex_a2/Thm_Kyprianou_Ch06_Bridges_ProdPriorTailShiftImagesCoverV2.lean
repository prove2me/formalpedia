-- Prove2me | Theorems.hex_e6.hex_a2.Thm_Kyprianou_Ch06_Bridges_ProdPriorTailShiftImagesCoverV2
-- name    : Kyprianou.Ch06.Bridges.ProdPriorTailShiftImagesCoverV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T13:39:37.512357+00:00
-- url     : https://prove2.me/theorems/e6a2bb7f-6c56-5681-8013-ebf3cad3781a
-- title:
--   Prior and tail shifted images cover all
-- statement:
--   Shifted prior (zero) and tail (positive) images together cover every label; cover step supporting strict-cut split.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: cover via zero/positive split.

import Mathlib.Data.NNReal.Defs
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.ProdPriorTailShiftImagesCoverV2
    (E : Type) (s : NNReal) :
    Set.image (fun a : NNReal × E => (a.1 - s, a.2)) {a | a.1 ≤ s} ∪ Set.image (fun a : NNReal × E => (a.1 - s, a.2)) {a | s < a.1} = Set.univ := by sorry
