-- Prove2me | Theorems.hex_f4.hex_58.Thm_SquareMaximality_inducedGrid_adj_iff
-- name    : SquareMaximality.inducedGrid_adj_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:57:43.429953+00:00
-- url     : https://prove2.me/theorems/f45838c2-ac56-58dc-b202-b733b709e500
-- title:
--   Square Maximality: induced Grid adj iff
-- statement:
--   The Square Maximality construction uses the induced Grid adj iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Graph.lean#L52-L54
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Graph.lean#L52-L54

import Definitions.hex_eb.hex_b6.Def_SquareMaximality_Geometry
import Definitions.hex_9e.hex_d0.Def_SquareMaximality_Graph
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality

theorem SquareMaximality.inducedGrid_adj_iff {S : Finset Point} (p q : {x : Point // x ∈ S}) :
    (inducedGrid S).Adj p q ↔ manhattanDist p.1 q.1 = 1 := by sorry
