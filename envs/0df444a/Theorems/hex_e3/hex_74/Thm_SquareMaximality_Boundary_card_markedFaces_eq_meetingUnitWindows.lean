-- Prove2me | Theorems.hex_e3.hex_74.Thm_SquareMaximality_Boundary_card_markedFaces_eq_meetingUnitWindows
-- name    : SquareMaximality.Boundary.card_markedFaces_eq_meetingUnitWindows
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:23:52.915019+00:00
-- url     : https://prove2.me/theorems/e374d46d-e964-5fae-b7e2-c40407a83313
-- title:
--   Boundary: card marked Faces eq meeting Unit Windows
-- statement:
--   Marked unit faces are precisely the unit-window starts counted by the
--   two-dimensional window development.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Faces.lean#L110-L125
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Faces.lean#L110-L125

import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Definitions.hex_81.hex_f5.Def_SquareMaximality_Boundary_Faces
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows

theorem SquareMaximality.Boundary.card_markedFaces_eq_meetingUnitWindows
    (R S : ℕ) (V : Finset LatticePoint) :
    (markedFaces R S V).card =
      (meetingRectangleWindowStarts R S 1 1 V).card := by sorry
