-- Prove2me | Theorems.hex_de.hex_70.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toSimpleGraph_adj_iff_toGraph_adj
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.toSimpleGraph_adj_iff_toGraph_adj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:59:23.876393+00:00
-- url     : https://prove2.me/theorems/de706489-8943-5b4a-9d4c-64b817fdc1d5
-- title:
--   Labeled Multigraph: to Simple Graph adj iff to Graph adj
-- statement:
--   The Labeled Multigraph construction uses the to Simple Graph adj iff to Graph adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Basic.lean#L147-L149
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Basic.lean#L147-L149

import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_a0.hex_7e.Def_SquareMaximality_Multigraph_Basic
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E : Type*} (G : LabeledMultigraph V E)
variable {e : E} {u v : V}

theorem SquareMaximality.Multigraph.LabeledMultigraph.toSimpleGraph_adj_iff_toGraph_adj (u v : V) :
    G.toSimpleGraph.Adj u v ↔ u ≠ v ∧ G.toGraph.Adj u v := by sorry
