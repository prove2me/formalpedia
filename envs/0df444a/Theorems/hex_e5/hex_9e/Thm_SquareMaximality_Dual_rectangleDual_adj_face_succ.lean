-- Prove2me | Theorems.hex_e5.hex_9e.Thm_SquareMaximality_Dual_rectangleDual_adj_face_succ
-- name    : SquareMaximality.Dual.rectangleDual_adj_face_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:20:02.91278+00:00
-- url     : https://prove2.me/theorems/e59ef017-10d1-5522-9965-2a025eced92e
-- title:
--   Dual: rectangle Dual adj face succ
-- statement:
--   Consecutive bounded faces in a column are dual-adjacent.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rectangle.lean#L363-L377
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rectangle.lean#L363-L377

import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
import Definitions.hex_59.hex_15.Def_SquareMaximality_Dual_Rectangle
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph

theorem SquareMaximality.Dual.rectangleDual_adj_face_succ
    {r s y : ℕ} (x : Fin (r - 1)) (hy : y + 1 < s - 1) :
    (rectangleDual r s).toSimpleGraph.Adj
      (some (boundedFaceAt x y (by omega)))
      (some (boundedFaceAt x (y + 1) hy)) := by sorry
