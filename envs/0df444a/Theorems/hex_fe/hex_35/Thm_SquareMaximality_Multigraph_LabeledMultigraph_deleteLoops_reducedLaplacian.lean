-- Prove2me | Theorems.hex_fe.hex_35.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_reducedLaplacian
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_reducedLaplacian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:03:16.18563+00:00
-- url     : https://prove2.me/theorems/fe355866-f5d5-5148-aa88-3f95a231c4dc
-- title:
--   Labeled Multigraph: delete Loops reduced Laplacian
-- statement:
--   The Labeled Multigraph construction uses the delete Loops reduced Laplacian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Laplacian.lean#L221-L225
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Laplacian.lean#L221-L225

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

theorem SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_reducedLaplacian (R : Type*) [CommRing R] [Fintype V] [Finite E]
    (root : V) :
    G.deleteLoops.reducedLaplacian R root = G.reducedLaplacian R root := by sorry
