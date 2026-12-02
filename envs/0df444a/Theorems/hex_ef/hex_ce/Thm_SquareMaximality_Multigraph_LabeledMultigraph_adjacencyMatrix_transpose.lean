-- Prove2me | Theorems.hex_ef.hex_ce.Thm_SquareMaximality_Multigraph_LabeledMultigraph_adjacencyMatrix_transpose
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.adjacencyMatrix_transpose
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:03:05.739429+00:00
-- url     : https://prove2.me/theorems/efce8e6e-f7c7-5b50-a68d-9f570f9f526a
-- title:
--   Labeled Multigraph: adjacency Matrix transpose
-- statement:
--   The Labeled Multigraph construction uses the adjacency Matrix transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Laplacian.lean#L124-L126
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Laplacian.lean#L124-L126

import Definitions.hex_a0.hex_7e.Def_SquareMaximality_Multigraph_Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_40.hex_6c.Def_SquareMaximality_Multigraph_Laplacian
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
open scoped Matrix
variable {V E : Type*} (G : LabeledMultigraph V E)
attribute [local instance] SquareMaximality.Multigraph.LabeledMultigraph.laplacianDecidableEqVertex

theorem SquareMaximality.Multigraph.LabeledMultigraph.adjacencyMatrix_transpose [Finite E] : G.adjacencyMatrixᵀ = G.adjacencyMatrix := by sorry
