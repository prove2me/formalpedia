-- Prove2me | Theorems.hex_f3.hex_c9.Thm_FiniteGraphFreeGroup_graphCoverRootVertex_projection
-- name    : FiniteGraphFreeGroup.graphCoverRootVertex_projection
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:05:11.587025+00:00
-- url     : https://prove2.me/theorems/f3c909de-6fe2-57a1-b4ba-00d9c51691be
-- title:
--   Finite Graph Free Group: graph Cover Root Vertex projection
-- statement:
--   The Finite Graph Free Group construction uses the graph Cover Root Vertex projection property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L289-L290
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L289-L290

import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_52.hex_e2.Def_FiniteGraphFreeGroup_Cover
import Definitions.hex_2e.hex_e2.Def_FiniteGraphFreeGroup_Realization
import Definitions.hex_19.hex_b8.Def_FiniteGraphFreeGroup_TopologicalCover
set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver
open unitInterval
noncomputable section
universe u
open FiniteGraphFreeGroup

theorem FiniteGraphFreeGroup.graphCoverRootVertex_projection {V : Type u} [Quiver.{u} V]
    (root : V) : (graphCoverRootVertex root).1 = root := by sorry

attribute [defeq] FiniteGraphFreeGroup.graphCoverRootVertex_projection
