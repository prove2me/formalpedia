-- Prove2me | Theorems.hex_e1.hex_be.Thm_SquareMaximality_Dual_interiorEventBlock_reachable_eq_vacancyDualEdges
-- name    : SquareMaximality.Dual.interiorEventBlock_reachable_eq_vacancyDualEdges
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:58:57.569267+00:00
-- url     : https://prove2.me/theorems/e1be620b-9004-511d-a71e-e1df77d150e9
-- title:
--   Dual: interior Event Block reachable eq vacancy Dual Edges
-- statement:
--   Every enumerated face-star tree block spans exactly the same contraction
--   components as all labels incident with that interior vacancy component.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/ForestEventsConstruction.lean#L1190-L1273
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/ForestEventsConstruction.lean#L1190-L1273

import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
import Definitions.hex_18.hex_66.Def_SquareMaximality_Dual_ForestProduct
import Definitions.hex_f7.hex_78.Def_SquareMaximality_Dual_InteriorTapp
import Definitions.hex_cf.hex_ae.Def_SquareMaximality_Dual_RectangleTransferCurrent
import Definitions.hex_82.hex_34.Def_SquareMaximality_Dual_ForestEventsConstruction
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
open Multigraph.LabeledMultigraph
noncomputable section

theorem SquareMaximality.Dual.interiorEventBlock_reachable_eq_vacancyDualEdges
    (R S : ℕ) (A : Finset Point)
    (i : Fin (Boundary.canonicalInteriorCount R S A))
    (j : Fin (interiorFaceStarTreeCount R S A i)) :
    ((rectangleDual (R + 1) (S + 1)).simpleGraphOn
      (interiorEventBlock R S A i j :
        Set (RectangleEdge (R + 1) (S + 1)))).Reachable =
    ((rectangleDual (R + 1) (S + 1)).simpleGraphOn
      (vacancyDualEdges (canonicalInteriorPrimal R S A i) :
        Set (RectangleEdge (R + 1) (S + 1)))).Reachable := by sorry
