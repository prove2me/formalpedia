-- Prove2me | Theorems.hex_f1.hex_b9.Thm_SquareMaximality_Boundary_card_encodedVacancies
-- name    : SquareMaximality.Boundary.card_encodedVacancies
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:12:11.285058+00:00
-- url     : https://prove2.me/theorems/f1b9f4f9-6e3e-5dc1-8bc4-9b83e745d29b
-- title:
--   Boundary: card encoded Vacancies
-- statement:
--   Encoded and integer-coordinate vacancy sets have the same cardinality.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Encoding.lean#L81-L85
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Encoding.lean#L81-L85

import Definitions.hex_a9.hex_05.Def_SquareMaximality_Boundary_Windows2D
import Definitions.hex_cf.hex_89.Def_SquareMaximality_Boundary_Degenerate
import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary

theorem SquareMaximality.Boundary.card_encodedVacancies (R S : ℕ) (A : Finset Point) :
    (encodedVacancies R S A).card =
      (rectangle 0 0 (R + 1) (S + 1) \ A).card := by sorry
