-- Prove2me | Theorems.hex_de.hex_60.Thm_SquareMaximality_Boundary_closedFaceWalkCount_sub_unmarked_eq_closedPlacementCount
-- name    : SquareMaximality.Boundary.closedFaceWalkCount_sub_unmarked_eq_closedPlacementCount
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:44:29.437306+00:00
-- url     : https://prove2.me/theorems/de606914-6737-53a1-8560-d176b7cea5b9
-- title:
--   Boundary: closed Face Walk Count sub unmarked eq closed Placement Count
-- statement:
--   Natural-number subtraction form, matching the manuscript's displayed
--   trace difference.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/TraceWalks.lean#L1023-L1029
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/TraceWalks.lean#L1023-L1029

import Definitions.hex_4b.hex_68.Def_SquareMaximality_Boundary_SeriesCharging
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open ClosedWalk

theorem SquareMaximality.Boundary.closedFaceWalkCount_sub_unmarked_eq_closedPlacementCount
    (R S : ℕ) (V : Finset LatticePoint) (n : ℕ) :
    closedFaceWalkCount (faceIndices R S) n -
      closedFaceWalkCount (unmarkedFaces R S V) n =
        closedPlacementCount R S V n := by sorry
