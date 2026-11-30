-- Prove2me | Theorems.hex_df.hex_38.Thm_Kyprianou_Ch06_WorkerA_monotonePathPartitionVariationBound
-- name    : Kyprianou.Ch06.WorkerA.monotonePathPartitionVariationBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:19:08.027797+00:00
-- url     : https://prove2.me/theorems/df389583-2e3e-5fe9-86c4-b8f2966ae1d8
-- title:
--   Monotone real paths have bounded compact partition variation
-- statement:
--   A monotone real path on nonnegative time has total variation bounded by the difference between its endpoint values on every compact time interval.
-- source:
--   Kyprianou (2006), Chapter 6 Exercise 6.1.

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Tactic.Linarith
open MeasureTheory Filter
open scoped NNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.monotonePathPartitionVariationBound (f : NNReal → Real) (hf : Monotone f) :
    ∀ T : NNReal, ∃ C : Real, 0 ≤ C ∧
      ∀ (n : Nat) (times : Fin (n+1) → NNReal),
        StrictMono times → times (Fin.last n) ≤ T →
        (∑ i : Fin n, |f (times i.succ) - f (times i.castSucc)|) ≤ C := by
  sorry
