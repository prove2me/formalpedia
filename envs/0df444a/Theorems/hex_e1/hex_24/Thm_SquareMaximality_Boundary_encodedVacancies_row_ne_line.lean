-- Prove2me | Theorems.hex_e1.hex_24.Thm_SquareMaximality_Boundary_encodedVacancies_row_ne_line
-- name    : SquareMaximality.Boundary.encodedVacancies_row_ne_line
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:13:07.885739+00:00
-- url     : https://prove2.me/theorems/e1247dca-db5a-50cb-9660-e2385fb031e9
-- title:
--   Boundary: encoded Vacancies row ne line
-- statement:
--   Likewise, no in-range row is entirely vacant.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Encoding.lean#L156-L169
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Encoding.lean#L156-L169

import Definitions.hex_a9.hex_05.Def_SquareMaximality_Boundary_Windows2D
import Definitions.hex_cf.hex_89.Def_SquareMaximality_Boundary_Degenerate
import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary

theorem SquareMaximality.Boundary.encodedVacancies_row_ne_line
    {R S : ℕ} {A : Finset Point}
    (hHull : IsRectHull A 0 0 (R + 1) (S + 1))
    (hconn : (inducedGrid A).Connected)
    {y : ℕ} (hy : y ≤ S) :
    row R (encodedVacancies R S A) y ≠ Windows.line R := by sorry
