-- Prove2me | Theorems.hex_dd.hex_ea.Thm_SquareMaximality_Dual_rectangleDual_adj_exterior_bottom
-- name    : SquareMaximality.Dual.rectangleDual_adj_exterior_bottom
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:19:58.996714+00:00
-- url     : https://prove2.me/theorems/ddeacdf2-80e9-52ac-842d-4f6f36709c49
-- title:
--   Dual: rectangle Dual adj exterior bottom
-- statement:
--   The exterior face is adjacent to every bottom-row bounded face.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rectangle.lean#L347-L355
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rectangle.lean#L347-L355

import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
import Definitions.hex_59.hex_15.Def_SquareMaximality_Dual_Rectangle
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph

theorem SquareMaximality.Dual.rectangleDual_adj_exterior_bottom
    {r s : ℕ} (hs : 2 ≤ s) (x : Fin (r - 1)) :
    (rectangleDual r s).toSimpleGraph.Adj none (some (bottomFace hs x)) := by sorry
