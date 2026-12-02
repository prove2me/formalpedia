-- Prove2me | Theorems.hex_f1.hex_93.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_adjacencyMultiplicity
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_adjacencyMultiplicity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:00:56.454613+00:00
-- url     : https://prove2.me/theorems/f193cd18-f2aa-50c5-8650-a137ee27a927
-- title:
--   Labeled Multigraph: delete Loops adjacency Multiplicity
-- statement:
--   The Labeled Multigraph construction uses the delete Loops adjacency Multiplicity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Laplacian.lean#L103-L109
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Laplacian.lean#L103-L109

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

theorem SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_adjacencyMultiplicity [Finite E] (u v : V) :
    G.deleteLoops.adjacencyMultiplicity u v = G.adjacencyMultiplicity u v := by sorry
