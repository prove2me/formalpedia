-- Prove2me | Theorems.hex_fa.hex_12.Thm_SquareMaximality_Dual_squareScanCurrent_containsUnitSquare
-- name    : SquareMaximality.Dual.squareScanCurrent_containsUnitSquare
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:22:16.863234+00:00
-- url     : https://prove2.me/theorems/fa127b6a-65f5-5188-9a46-963b41420a39
-- title:
--   Dual: square Scan Current contains Unit Square
-- statement:
--   Every scan current has a complete unit square immediately to its
--   northwest.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappBulkGeometry.lean#L330-L350
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappBulkGeometry.lean#L330-L350

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_a4.hex_c9.Def_SquareMaximality_Dual_TappBulkGeometry
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual

theorem SquareMaximality.Dual.squareScanCurrent_containsUnitSquare
    (z : Boundary.LatticePoint) {n X Y : ℕ}
    (hx : z.1 + 1 < X) (hy : z.2 + 1 < Y)
    (hX : X ≤ n) (hY : Y ≤ n) (d : SquareScanShift n X Y) :
    ContainsUnitSquare (squareGrid n) (squareGridCoord n)
      (z.1 + d.1.1, z.2 + d.2.1) := by sorry
