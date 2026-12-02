-- Prove2me | Theorems.hex_fb.hex_3d.Thm_FiniteGraphFreeGroup_graphCoverTreeFoldCoordinate_negative
-- name    : FiniteGraphFreeGroup.graphCoverTreeFoldCoordinate_negative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:11:05.534182+00:00
-- url     : https://prove2.me/theorems/fb3d9354-258a-5e32-adba-01445eb05386
-- title:
--   Finite Graph Free Group: graph Cover Tree Fold Coordinate negative
-- statement:
--   The Finite Graph Free Group construction uses the graph Cover Tree Fold Coordinate negative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalComparison.lean#L857-L862
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalComparison.lean#L857-L862

import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.GroupTheory.FreeGroup.Reduce
import Definitions.hex_52.hex_e2.Def_FiniteGraphFreeGroup_Cover
import Definitions.hex_2e.hex_e2.Def_FiniteGraphFreeGroup_Realization
import Definitions.hex_19.hex_b8.Def_FiniteGraphFreeGroup_TopologicalCover
import Definitions.hex_82.hex_0a.Def_FiniteGraphFreeGroup_TreeContraction
import Definitions.hex_6e.hex_4d.Def_FiniteGraphFreeGroup_Consequences
import Definitions.hex_34.hex_eb.Def_FiniteGraphFreeGroup_TopologicalComparison
set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver
open unitInterval
open ContinuousMap
noncomputable section
universe u
open FiniteGraphFreeGroup
variable {V : Type u} [Quiver.{u} V]

theorem FiniteGraphFreeGroup.graphCoverTreeFoldCoordinate_negative {V : Type u} [Quiver.{u} V]
    [WeaklyConnected V] (root : V) {a b : graphCoverVertex root}
    (e : a ⟶ b) (h : Sum.inr e ∈ graphCoverSymmetricTree root b a) :
    graphCoverTreeFoldCoordinate root
        ⟨b, a, ⟨Sum.inr e, h⟩⟩ = graphRealizationIntervalSymm := by sorry
