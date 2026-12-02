-- Prove2me | Theorems.hex_fe.hex_2d.Thm_SquareMaximality_inducedGrid_adj
-- name    : SquareMaximality.inducedGrid_adj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:57:52.751284+00:00
-- url     : https://prove2.me/theorems/fe2dd126-35fe-576d-b9a0-6688b0dbf35e
-- title:
--   Square Maximality: induced Grid adj
-- statement:
--   The Square Maximality construction uses the induced Grid adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Graph.lean#L47-L49
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Graph.lean#L47-L49

import Definitions.hex_eb.hex_b6.Def_SquareMaximality_Geometry
import Definitions.hex_9e.hex_d0.Def_SquareMaximality_Graph
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality

theorem SquareMaximality.inducedGrid_adj {S : Finset Point} (p q : {x : Point // x ∈ S}) :
    (inducedGrid S).Adj p q ↔ squareLattice.Adj p.1 q.1 := by sorry
