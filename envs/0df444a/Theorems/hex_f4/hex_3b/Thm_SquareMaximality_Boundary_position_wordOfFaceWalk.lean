-- Prove2me | Theorems.hex_f4.hex_3b.Thm_SquareMaximality_Boundary_position_wordOfFaceWalk
-- name    : SquareMaximality.Boundary.position_wordOfFaceWalk
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:44:04.157159+00:00
-- url     : https://prove2.me/theorems/f43bba66-c135-5f88-a63a-67626386cf55
-- title:
--   Boundary: position word Of Face Walk
-- statement:
--   The Boundary construction uses the position word Of Face Walk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/TraceWalks.lean#L70-L81
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/TraceWalks.lean#L70-L81

import Definitions.hex_4b.hex_68.Def_SquareMaximality_Boundary_SeriesCharging
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open ClosedWalk

theorem SquareMaximality.Boundary.position_wordOfFaceWalk {U : Finset LatticePoint}
    {z w : {p // p ∈ U}} (p : (faceGraph U).Walk z w)
    {t : ℕ} (ht : t ≤ p.length) :
    position (wordOfFaceWalk p) t =
      latticePointToPoint (p.getVert t).1 - latticePointToPoint z.1 := by sorry
