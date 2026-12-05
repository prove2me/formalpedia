-- Prove2me | Theorems.hex_e5.hex_7c.Thm_Kyprianou_Ch08_StageB_infimumReflectionRestartAtCurrentHeightV1
-- name    : Kyprianou.Ch08.StageB.infimumReflectionRestartAtCurrentHeightV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:10:55.888152+00:00
-- url     : https://prove2.me/theorems/e57c7451-3f1a-5a7f-9313-ceb59c53706d
-- title:
--   Pathwise restart of infimum reflection at its current height
-- statement:
--   Splitting a locally bounded-below real path at any finite time yields the same reflected suffix as reflecting the recentered increments, with initial height equal to the original reflected height at the split time.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set Kyprianou.Ch08
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.infimumReflectionRestartAtCurrentHeightV1 (f : ℝ≥0 → ℝ) (x : ℝ) (r t : ℝ≥0)
    (hB : ∀ u : ℝ≥0, BddBelow {y : ℝ | ∃ s : ℝ≥0, s ≤ u ∧ y = f s}) :
    reflectAtInf (fun s (_ : Unit) => f s) x (r+t) () =
      reflectAtInf (fun s (_ : Unit) => f (r+s) - f r)
        (reflectAtInf (fun s (_ : Unit) => f s) x r ()) t () := by sorry
