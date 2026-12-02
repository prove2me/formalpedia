-- Prove2me | Theorems.hex_ea.hex_4e.Thm_SquareMaximality_Boundary_closedPlacementCount_odd
-- name    : SquareMaximality.Boundary.closedPlacementCount_odd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:40:02.260692+00:00
-- url     : https://prove2.me/theorems/ea4ea4fd-52f7-50d2-941c-11eecbf53bf5
-- title:
--   Boundary: closed Placement Count odd
-- statement:
--   Odd-length closed words, and hence their placement count, vanish.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SeriesCharging.lean#L107-L110
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SeriesCharging.lean#L107-L110

import Definitions.hex_d6.hex_fd.Def_SquareMaximality_Boundary_WalkCharging
import Definitions.hex_23.hex_e4.Def_SquareMaximality_ClosedWalk_Symmetry
import Definitions.hex_4b.hex_68.Def_SquareMaximality_Boundary_SeriesCharging
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open ClosedWalk

theorem SquareMaximality.Boundary.closedPlacementCount_odd
    (R S : ℕ) (V : Finset LatticePoint) (a : ℕ) :
    closedPlacementCount R S V (2 * a + 1) = 0 := by sorry
