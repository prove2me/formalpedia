-- Prove2me | Theorems.hex_f0.hex_19.Thm_SquareMaximality_Multigraph_LabeledMultigraph_contractWithLoops_isLoop_of_mem
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.contractWithLoops_isLoop_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:20:36.300156+00:00
-- url     : https://prove2.me/theorems/f0198152-1e77-574d-907e-98180f467cd5
-- title:
--   Labeled Multigraph: contract With Loops is Loop of mem
-- statement:
--   Every selected nonloop label becomes a loop after its component is
--   contracted.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Contraction.lean#L60-L79
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Contraction.lean#L60-L79

import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Definitions.hex_dd.hex_34.Def_SquareMaximality_Multigraph_Contraction
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E Q : Type*} (G : LabeledMultigraph V E)

theorem SquareMaximality.Multigraph.LabeledMultigraph.contractWithLoops_isLoop_of_mem
    {F : Finset E} {e : E} (heF : e ∈ F) (he : ¬G.IsLoop e) :
    (G.contractWithLoops F).IsLoop e := by sorry
