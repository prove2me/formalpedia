-- Prove2me | Theorems.hex_f1.hex_8a.Thm_SquareMaximality_Boundary_encodedVacancies_column_ne_line
-- name    : SquareMaximality.Boundary.encodedVacancies_column_ne_line
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:13:07.825675+00:00
-- url     : https://prove2.me/theorems/f18a73c6-e557-5f05-868f-3bb5d00452ef
-- title:
--   Boundary: encoded Vacancies column ne line
-- statement:
--   In particular, no in-range column is entirely vacant.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Encoding.lean#L140-L153
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Encoding.lean#L140-L153

import Definitions.hex_a9.hex_05.Def_SquareMaximality_Boundary_Windows2D
import Definitions.hex_cf.hex_89.Def_SquareMaximality_Boundary_Degenerate
import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary

theorem SquareMaximality.Boundary.encodedVacancies_column_ne_line
    {R S : ℕ} {A : Finset Point}
    (hHull : IsRectHull A 0 0 (R + 1) (S + 1))
    (hconn : (inducedGrid A).Connected)
    {x : ℕ} (hx : x ≤ R) :
    column S (encodedVacancies R S A) x ≠ Windows.line S := by sorry
