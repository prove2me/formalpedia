-- Prove2me | Theorems.hex_fd.hex_db.Thm_strictPrefixSupLeftContinuousV1
-- name    : strictPrefixSupLeftContinuousV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T13:04:56.166378+00:00
-- url     : https://prove2.me/theorems/fddb94c8-95da-5d32-8b37-88443d251d0f
-- title:
--   Left continuity of a strict-prefix supremum
-- statement:
--   At a positive time, the supremum of values at strictly preceding selected times is the limit of those same strict-prefix suprema from the left, provided the selected times include zero and the terminal prefix is bounded above.
-- source:
--   Kyprianou (2006), Theorem 7.7 proof, pre-crossing kernel

import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set Filter
open scoped NNReal Topology
set_option autoImplicit false

theorem strictPrefixSupLeftContinuousV1
    {E : Type} [ConditionallyCompleteLinearOrder E] [TopologicalSpace E] [OrderTopology E]
    (f : NNReal → E) (A : Set NNReal) (h0 : 0 ∈ A) (t : NNReal)
    (ht : 0 < t) (hb : BddAbove {x | ∃ s ∈ A, s < t ∧ f s = x}) :
    Tendsto (fun u : NNReal => sSup {x | ∃ s ∈ A, s < u ∧ f s = x})
      (nhdsWithin t (Iio t)) (nhds (sSup {x | ∃ s ∈ A, s < t ∧ f s = x})) := by sorry
