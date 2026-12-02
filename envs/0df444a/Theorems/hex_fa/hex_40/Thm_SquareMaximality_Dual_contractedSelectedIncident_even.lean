-- Prove2me | Theorems.hex_fa.hex_40.Thm_SquareMaximality_Dual_contractedSelectedIncident_even
-- name    : SquareMaximality.Dual.contractedSelectedIncident_even
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:56:51.991365+00:00
-- url     : https://prove2.me/theorems/fa402a37-d1ad-5200-b42e-87b7499c714e
-- title:
--   Dual: contracted Selected Incident even
-- statement:
--   Even labelled degrees descend to every contraction component for any
--   selected family whose labels survive the contraction.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/PlanarComplement.lean#L3793-L3805
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/PlanarComplement.lean#L3793-L3805

import Definitions.hex_ff.hex_15.Def_SquareMaximality_Dual_BoundaryDeterminants
import Definitions.hex_b2.hex_69.Def_SquareMaximality_Multigraph_ContractionTrees
import Definitions.hex_33.hex_d7.Def_SquareMaximality_Boundary_Euler
import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
open Multigraph.LabeledMultigraph
noncomputable section
attribute [local instance] SquareMaximality.Dual.planarComplementContractedVertexFintype

theorem SquareMaximality.Dual.contractedSelectedIncident_even
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
    (H : LabeledMultigraph V E) (D B : Finset E)
    (hloop : ∀ e ∈ B, ¬H.IsLoop e)
    (heven : ∀ v, Even (Nat.card (SelectedIncidentLabels H B v)))
    (hsurvive : ∀ e ∈ B, ¬(H.contractWithLoops D).IsLoop e)
    (c : (H.simpleGraphOn (D : Set E)).ConnectedComponent) :
    Even (Nat.card (SelectedIncidentLabels (H.contract D)
      (contractedSelectedLabelsOfSurvive H D B hsurvive) c)) := by sorry
