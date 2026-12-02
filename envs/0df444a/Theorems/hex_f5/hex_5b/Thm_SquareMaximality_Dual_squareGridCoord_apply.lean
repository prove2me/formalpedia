-- Prove2me | Theorems.hex_f5.hex_5b.Thm_SquareMaximality_Dual_squareGridCoord_apply
-- name    : SquareMaximality.Dual.squareGridCoord_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:20:04.777289+00:00
-- url     : https://prove2.me/theorems/f55bac66-a07f-560c-8d5e-d3535fa0c5bb
-- title:
--   Dual: square Grid Coord apply
-- statement:
--   The Dual construction uses the square Grid Coord apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappBulkGeometry.lean#L54-L56
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappBulkGeometry.lean#L54-L56

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_a4.hex_c9.Def_SquareMaximality_Dual_TappBulkGeometry
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual

theorem SquareMaximality.Dual.squareGridCoord_apply (n : ℕ) (p : Fin n × Fin n) :
    squareGridCoord n p = (p.1.1, p.2.1) := by sorry

attribute [defeq] SquareMaximality.Dual.squareGridCoord_apply
