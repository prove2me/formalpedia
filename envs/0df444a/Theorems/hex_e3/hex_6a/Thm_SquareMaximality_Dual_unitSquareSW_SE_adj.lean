-- Prove2me | Theorems.hex_e3.hex_6a.Thm_SquareMaximality_Dual_unitSquareSW_SE_adj
-- name    : SquareMaximality.Dual.unitSquareSW_SE_adj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:18:22.330919+00:00
-- url     : https://prove2.me/theorems/e36aa9de-1906-5a57-b5a1-19e57153e2e0
-- title:
--   Dual: unit Square SW SE adj
-- statement:
--   The Dual construction uses the unit Square SW SE adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappSeries.lean#L905-L918
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappSeries.lean#L905-L918

import Definitions.hex_c2.hex_17.Def_SquareMaximality_Dual_TappResistance
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators

theorem SquareMaximality.Dual.unitSquareSW_SE_adj
    {V : Type*} {G : SimpleGraph V}
    {coord : V ↪ Boundary.LatticePoint} {z : Boundary.LatticePoint}
    (h : ContainsUnitSquare G coord z) :
    G.Adj (unitSquareSWVertex h) (unitSquareSEVertex h) := by sorry
