-- Prove2me | Theorems.hex_f1.hex_91.Thm_SquareMaximality_ClosedWalk_visitedX_eq_Icc
-- name    : SquareMaximality.ClosedWalk.visitedX_eq_Icc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:34:00.608711+00:00
-- url     : https://prove2.me/theorems/f1914ac3-b029-5651-9226-ff6d8cb34a94
-- title:
--   Closed Walk: visited X eq Icc
-- statement:
--   The Closed Walk construction uses the visited X eq Icc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneFirstHit.lean#L141-L150
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneFirstHit.lean#L141-L150

import Definitions.hex_5b.hex_4b.Def_SquareMaximality_ClosedWalk_PlaneReflection
import Definitions.hex_90.hex_3d.Def_SquareMaximality_ClosedWalk_PlaneFirstHit
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.visitedX_eq_Icc {n : ℕ} (ω : Word n) :
    visitedX ω = Finset.Icc ((visitedX ω).min' (visitedX_nonempty ω))
      ((visitedX ω).max' (visitedX_nonempty ω)) := by sorry
