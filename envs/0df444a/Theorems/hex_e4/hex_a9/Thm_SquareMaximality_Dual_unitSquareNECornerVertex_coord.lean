-- Prove2me | Theorems.hex_e4.hex_a9.Thm_SquareMaximality_Dual_unitSquareNECornerVertex_coord
-- name    : SquareMaximality.Dual.unitSquareNECornerVertex_coord
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:17:59.194898+00:00
-- url     : https://prove2.me/theorems/e4a97076-1876-50f5-839f-222e7bc6302a
-- title:
--   Dual: unit Square NECorner Vertex coord
-- statement:
--   The Dual construction uses the unit Square NECorner Vertex coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappSeries.lean#L877-L884
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappSeries.lean#L877-L884

import Definitions.hex_c2.hex_17.Def_SquareMaximality_Dual_TappResistance
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators

theorem SquareMaximality.Dual.unitSquareNECornerVertex_coord
    {V : Type*} {G : SimpleGraph V}
    {coord : V ↪ Boundary.LatticePoint} {z : Boundary.LatticePoint}
    (h : ContainsUnitSquare G coord z) :
    coord (unitSquareNECornerVertex h) = (z.1 + 1, z.2 + 1) := by sorry
