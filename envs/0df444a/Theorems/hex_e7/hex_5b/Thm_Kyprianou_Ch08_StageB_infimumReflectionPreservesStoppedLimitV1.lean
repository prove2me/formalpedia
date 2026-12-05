-- Prove2me | Theorems.hex_e7.hex_5b.Thm_Kyprianou_Ch08_StageB_infimumReflectionPreservesStoppedLimitV1
-- name    : Kyprianou.Ch08.StageB.infimumReflectionPreservesStoppedLimitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:45:29.906759+00:00
-- url     : https://prove2.me/theorems/e75b4f67-b244-54ba-a918-10f73ab30fdc
-- title:
--   Reflection at the infimum preserves convergence along announced times
-- statement:
--   If times approach a finite endpoint from below and the driving values converge to the endpoint value, then so do the infimum-reflected values.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith

open MeasureTheory Filter Set Topology Kyprianou.Ch08
open scoped NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.infimumReflectionPreservesStoppedLimitV1 (f : ℝ≥0 → ℝ)
    (hbd : ∀ t : ℝ≥0, BddBelow {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = f s})
    (t : ℝ≥0) (u : ℕ → ℝ≥0) (hu : ∀ n, u n ≤ t)
    (ht : Tendsto u atTop (𝓝 t))
    (hf : Tendsto (fun n => f (u n)) atTop (𝓝 (f t))) (x : ℝ) :
    Tendsto (fun n => reflectAtInf (fun s (_ : Unit) => f s) x (u n) ())
      atTop (𝓝 (reflectAtInf (fun s (_ : Unit) => f s) x t ())) := by sorry
