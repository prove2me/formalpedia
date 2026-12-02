-- Prove2me | Theorems.hex_e6.hex_f7.Thm_SquareMaximality_Multigraph_LabeledMultigraph_containmentRatio_eq_contract_ratio
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.containmentRatio_eq_contract_ratio
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:26:48.100749+00:00
-- url     : https://prove2.me/theorems/e6f7db46-419f-51f9-9c50-ad1ccd06927f
-- title:
--   Labeled Multigraph: containment Ratio eq contract ratio
-- statement:
--   The corresponding uniform-spanning-tree probability ratio identity.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/ContractionTrees.lean#L710-L714
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/ContractionTrees.lean#L710-L714

import Definitions.hex_dd.hex_34.Def_SquareMaximality_Multigraph_Contraction
import Definitions.hex_cd.hex_27.Def_SquareMaximality_Multigraph_Events
import Definitions.hex_b2.hex_69.Def_SquareMaximality_Multigraph_ContractionTrees
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E : Type*} (G : LabeledMultigraph V E)
attribute [local instance] SquareMaximality.Multigraph.LabeledMultigraph.contractionTreesDecidableEqEdge
attribute [local instance] SquareMaximality.Multigraph.LabeledMultigraph.contractionTreesDecidableEqVertex

theorem SquareMaximality.Multigraph.LabeledMultigraph.containmentRatio_eq_contract_ratio
    [Fintype V] [Fintype E] {F : Finset E} (hF : G.IsEdgeForest F) :
    G.containmentRatio F =
      ((G.contract F).spanningTreeCount : ℝ) / (G.spanningTreeCount : ℝ) := by sorry
