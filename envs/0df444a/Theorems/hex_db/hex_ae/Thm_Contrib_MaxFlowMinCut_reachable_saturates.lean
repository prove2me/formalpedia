-- Prove2me | Theorems.hex_db.hex_ae.Thm_Contrib_MaxFlowMinCut_reachable_saturates
-- name    : Contrib.MaxFlowMinCut.reachable_saturates
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:22:41.35197+00:00
-- url     : https://prove2.me/theorems/dbae934c-7020-5c4a-a936-86f69f7cf915
-- title:
--   Max Flow Min Cut: reachable saturates
-- statement:
--   **The residual-reachable set saturates its outgoing edges.** If a node `u` is
--   reachable and `v` is not, the edge `u → v` has no residual capacity, hence is saturated.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/MaxFlowMinCut.lean#L505-L517
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/MaxFlowMinCut.lean#L505-L517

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

theorem Contrib.MaxFlowMinCut.reachable_saturates {Net : Network N} (F : Flow Net)
    {u v : N} (hu : u ∈ reachableSet F) (hv : v ∉ reachableSet F) :
    F.f u v = Net.cap u v := by sorry
