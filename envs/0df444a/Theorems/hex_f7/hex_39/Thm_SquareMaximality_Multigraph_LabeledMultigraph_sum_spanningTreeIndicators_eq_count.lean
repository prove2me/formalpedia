-- Prove2me | Theorems.hex_f7.hex_39.Thm_SquareMaximality_Multigraph_LabeledMultigraph_sum_spanningTreeIndicators_eq_count
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.sum_spanningTreeIndicators_eq_count
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:15:27.13953+00:00
-- url     : https://prove2.me/theorems/f739431d-6b7d-5462-9498-d77e08ca6e6c
-- title:
--   Labeled Multigraph: sum spanning Tree Indicators eq count
-- statement:
--   Summing the spanning-tree indicators over all edge sets of the required
--   cardinality gives the labelled spanning-tree count.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Inputs/MatrixTreeTheorem.lean#L88-L117
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Inputs/MatrixTreeTheorem.lean#L88-L117

import Definitions.hex_7f.hex_6c.Def_SquareMaximality_Inputs_MatrixTreeProof
import Definitions.hex_34.hex_44.Def_SquareMaximality_LinearAlgebra_GramCauchyBinet
import Definitions.hex_24.hex_5d.Def_SquareMaximality_Inputs_MatrixTreeTheorem
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open scoped BigOperators Matrix
open SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
noncomputable section
universe uV uE
variable {V : Type uV} {E : Type uE} [DecidableEq V]
    (G : LabeledMultigraph V E)
attribute [local instance] SquareMaximality.Multigraph.LabeledMultigraph.matrixTreeTheoremDecidableEqE
attribute [local instance 100] SquareMaximality.Multigraph.LabeledMultigraph.matrixTreeTheoremDecidable

theorem SquareMaximality.Multigraph.LabeledMultigraph.sum_spanningTreeIndicators_eq_count
    [Fintype V] [Fintype E] (root : V) :
    (∑ F ∈ Finset.univ.powersetCard (Fintype.card (AwayFrom root)),
        if G.IsSpanningTree F then (1 : ℤ) else 0) =
      (G.spanningTreeCount : ℤ) := by sorry
