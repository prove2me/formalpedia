-- Prove2me | Theorems.hex_f2.hex_82.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_ends
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_ends
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:58:29.402407+00:00
-- url     : https://prove2.me/theorems/f282bef6-8b2e-5276-86e0-30e663671100
-- title:
--   Labeled Multigraph: delete Loops ends
-- statement:
--   The Labeled Multigraph construction uses the delete Loops ends property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Basic.lean#L77-L78
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Basic.lean#L77-L78

import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_a0.hex_7e.Def_SquareMaximality_Multigraph_Basic
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E : Type*} (G : LabeledMultigraph V E)
variable {e : E} {u v : V}

theorem SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_ends (e : G.NonLoopEdge) : G.deleteLoops.ends e = G.ends e.1 := by sorry

attribute [defeq] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_ends
