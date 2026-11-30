-- Prove2me | Theorems.hex_e9.hex_7e.Thm_Kyprianou_Ch05_strictPassageWindowEquivV1
-- name    : Kyprianou.Ch05.strictPassageWindowEquivV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:08:40.421061+00:00
-- url     : https://prove2.me/theorems/e97e73d4-5cf0-589a-a63a-5ee3f3ab02db
-- title:
--   strictPassageWindowEquivV1
-- statement:
--   The path visits the half-open spatial window before death exactly when the lower passage clock survives and its post-passage position lies below the upper endpoint.
-- source:
--   Kyprianou (2006), Chapter 5, Lemmas 5.10–5.11

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology

theorem Kyprianou.Ch05.strictPassageWindowEquivV1
    (f : NNReal → ℝ) (hf : StrictMono f) (hz : f 0 = 0)
    (hr : ∀ t : NNReal, ContinuousWithinAt f (Ici t) t)
    (r x : ℝ) (hrpos : 0 < r) (T e : ENNReal)
    (hT : T = sInf ((fun t : NNReal => (t : ENNReal)) '' {t : NNReal | 0 < t ∧ r < f t})) :
    (∃ s : NNReal, (s : ENNReal) < e ∧ r ≤ f s ∧ f s < x) ↔
      T < e ∧ f T.toNNReal < x := by sorry
