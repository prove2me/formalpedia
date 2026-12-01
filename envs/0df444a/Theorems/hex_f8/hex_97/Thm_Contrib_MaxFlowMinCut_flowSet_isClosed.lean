-- Prove2me | Theorems.hex_f8.hex_97.Thm_Contrib_MaxFlowMinCut_flowSet_isClosed
-- name    : Contrib.MaxFlowMinCut.flowSet_isClosed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:22:39.196166+00:00
-- url     : https://prove2.me/theorems/f897768e-392b-5779-8ab6-359c4dbca3d1
-- title:
--   Max Flow Min Cut: flow Set is Closed
-- statement:
--   The Max Flow Min Cut construction uses the flow Set is Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/MaxFlowMinCut.lean#L526-L550
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/MaxFlowMinCut.lean#L526-L550

module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Chain
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.Continuity
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.MetricSpace.Bounded
public import Definitions.hex_b3.hex_fa.Def_LeanPool_MaxFlowMinCut
set_option autoImplicit true
@[expose] public section
public section
open Contrib Contrib.MaxFlowMinCut
open Finset
variable {N : Type*} [Fintype N] [DecidableEq N]

theorem Contrib.MaxFlowMinCut.flowSet_isClosed (Net : Network N) : IsClosed (FlowSet Net) := by sorry
