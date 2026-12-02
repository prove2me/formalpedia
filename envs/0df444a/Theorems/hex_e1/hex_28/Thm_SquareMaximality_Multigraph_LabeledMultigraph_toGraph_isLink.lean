-- Prove2me | Theorems.hex_e1.hex_28.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toGraph_isLink
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.toGraph_isLink
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:58:41.763629+00:00
-- url     : https://prove2.me/theorems/e128601f-a297-5e2b-975d-7d166368a715
-- title:
--   Labeled Multigraph: to Graph is Link
-- statement:
--   The Labeled Multigraph construction uses the to Graph is Link property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Basic.lean#L123-L124
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Basic.lean#L123-L124

import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_a0.hex_7e.Def_SquareMaximality_Multigraph_Basic
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E : Type*} (G : LabeledMultigraph V E)
variable {e : E} {u v : V}

theorem SquareMaximality.Multigraph.LabeledMultigraph.toGraph_isLink (e : E) (u v : V) : G.toGraph.IsLink e u v ↔ G.IsLink e u v := by sorry
