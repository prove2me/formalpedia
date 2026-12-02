-- Prove2me | Theorems.hex_f9.hex_19.Thm_SquareMaximality_Boundary_placedPartialSums_subset_box
-- name    : SquareMaximality.Boundary.placedPartialSums_subset_box
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:40:15.588825+00:00
-- url     : https://prove2.me/theorems/f9193daf-a9c8-5700-9a0d-f010a4ed1227
-- title:
--   Boundary: placed Partial Sums subset box
-- statement:
--   The Boundary construction uses the placed Partial Sums subset box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/WalkCharging.lean#L81-L87
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/WalkCharging.lean#L81-L87

import Definitions.hex_81.hex_f5.Def_SquareMaximality_Boundary_Faces
import Definitions.hex_ea.hex_c8.Def_SquareMaximality_Boundary_KingRuns
import Definitions.hex_eb.hex_55.Def_SquareMaximality_ClosedWalk_All
import Definitions.hex_d6.hex_fd.Def_SquareMaximality_Boundary_WalkCharging
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows
open ClosedWalk

theorem SquareMaximality.Boundary.placedPartialSums_subset_box
    {n : ℕ} (ω : Word n) (x y : ℕ) :
    placedPartialSums ω x y ⊆ rectangleWindow x y (spanX ω) (spanY ω) := by sorry
