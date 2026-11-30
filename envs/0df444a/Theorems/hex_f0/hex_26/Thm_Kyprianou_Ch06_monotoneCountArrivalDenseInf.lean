-- Prove2me | Theorems.hex_f0.hex_26.Thm_Kyprianou_Ch06_monotoneCountArrivalDenseInf
-- name    : Kyprianou.Ch06.monotoneCountArrivalDenseInf
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T12:19:01.527399+00:00
-- url     : https://prove2.me/theorems/f026e2b1-8bb2-5d78-b47a-1d7d9075eae6
-- title:
--   Monotone count arrival infimum over dense time set
-- statement:
--   For a monotone nonnegative integer count path the infimum of positive-count positive times is unchanged when restricted to a dense subset of time. This pathwise lemma separates the order argument from measurability.
-- source:
--   Kyprianou (2006), Lemma 6.18, supporting clock measurability.

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.monotoneCountArrivalDenseInf
    (g : NNReal → Nat) (hg : Monotone g)
    (D : Set NNReal) (hdense : Dense D) :
    (⨅ q : D, if 0 < q.val ∧ 0 < g q.val then
      (q.val : WithTop NNReal) else ⊤) =
    sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
      {t : NNReal | 0 < t ∧ 0 < g t}) := by sorry
