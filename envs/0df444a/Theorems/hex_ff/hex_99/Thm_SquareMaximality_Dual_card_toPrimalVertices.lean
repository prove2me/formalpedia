-- Prove2me | Theorems.hex_ff.hex_99.Thm_SquareMaximality_Dual_card_toPrimalVertices
-- name    : SquareMaximality.Dual.card_toPrimalVertices
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:24:08.085353+00:00
-- url     : https://prove2.me/theorems/ff9935a4-e572-524f-a3ee-b6a684b26b8c
-- title:
--   Dual: card to Primal Vertices
-- statement:
--   The Dual construction uses the card to Primal Vertices property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Encoding.lean#L85-L94
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Encoding.lean#L85-L94

import Definitions.hex_3a.hex_9a.Def_SquareMaximality_Dual_Vacancies
import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Definitions.hex_2e.hex_82.Def_SquareMaximality_Dual_Encoding
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual

theorem SquareMaximality.Dual.card_toPrimalVertices
    (R S : ℕ) (V : Finset Boundary.LatticePoint)
    (hV : V ⊆ Boundary.grid R S) :
    (toPrimalVertices R S V hV).card = V.card := by sorry
