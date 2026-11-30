-- Prove2me | Theorems.hex_e2.hex_0b.Thm_closure_mem_le_sSup
-- name    : closure_mem_le_sSup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:52:22.702167+00:00
-- url     : https://prove2.me/theorems/e20bd3ac-4c4b-5e13-ad94-26f0189a601c
-- title:
--   closure mem le s Sup: closure mem le s Sup
-- statement:
--   The closure mem le s Sup construction uses the closure mem le s Sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SeparableSpaceSup.lean#L16-L24
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SeparableSpaceSup.lean#L16-L24

import Mathlib.Topology.Bases
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Topology.Order.Lattice
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Definitions.hex_6b.hex_52.Def_SLT_SeparableSpaceSup
set_option autoImplicit false
universe u v
open TopologicalSpace

theorem closure_mem_le_sSup {E : Type v} [ConditionallyCompleteLattice E] [TopologicalSpace E] [OrderClosedTopology E]
  {s : Set E} (hs' : BddAbove s) {b : E} (hb : b ∈ closure s) :
  b ≤ sSup s := by sorry
