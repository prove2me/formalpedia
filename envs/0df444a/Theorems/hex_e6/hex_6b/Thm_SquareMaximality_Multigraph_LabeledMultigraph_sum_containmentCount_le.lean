-- Prove2me | Theorems.hex_e6.hex_6b.Thm_SquareMaximality_Multigraph_LabeledMultigraph_sum_containmentCount_le
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.sum_containmentCount_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:20:51.809886+00:00
-- url     : https://prove2.me/theorems/e66b1d5f-44fc-55b4-8aed-fdcc0eea9b4f
-- title:
--   Labeled Multigraph: sum containment Count le
-- statement:
--   The total number of trees in pairwise incompatible containment events is
--   at most the total number of ambient spanning trees.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Incompatible.lean#L46-L63
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Incompatible.lean#L46-L63

import Definitions.hex_cd.hex_27.Def_SquareMaximality_Multigraph_Events
import Mathlib.Algebra.BigOperators.Field
import Definitions.hex_b7.hex_1f.Def_SquareMaximality_Multigraph_Incompatible
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E ι : Type*} (G : LabeledMultigraph V E)
variable [Fintype V] [Fintype E] [Fintype ι]
attribute [local instance] SquareMaximality.Multigraph.LabeledMultigraph.incompatibleDecidableEqEdge

theorem SquareMaximality.Multigraph.LabeledMultigraph.sum_containmentCount_le
    {F : ι → Finset E} (hF : G.PairwiseIncompatible F) :
    ∑ i, G.containmentCount (F i) ≤ G.spanningTreeCount := by sorry
