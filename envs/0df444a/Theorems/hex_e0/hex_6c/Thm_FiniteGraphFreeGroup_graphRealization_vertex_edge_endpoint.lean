-- Prove2me | Theorems.hex_e0.hex_6c.Thm_FiniteGraphFreeGroup_graphRealization_vertex_edge_endpoint
-- name    : FiniteGraphFreeGroup.graphRealization_vertex_edge_endpoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:06:00.381156+00:00
-- url     : https://prove2.me/theorems/e06ce87e-f041-546f-b2be-f8c2a996da67
-- title:
--   Finite Graph Free Group: graph Realization vertex edge endpoint
-- statement:
--   The Finite Graph Free Group construction uses the graph Realization vertex edge endpoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L230-L241
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L230-L241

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

theorem FiniteGraphFreeGroup.graphRealization_vertex_edge_endpoint {V : Type u} [Quiver.{u} V]
    {v : V} {e : Quiver.Total V} {t : I}
    (h : graphRealizationQuotient (Sum.inl (graphDiscreteVertex v)) =
      graphRealizationQuotient (Sum.inr ⟨graphDiscreteEdge e, t⟩)) :
    t = 0 ∨ t = 1 := by sorry
