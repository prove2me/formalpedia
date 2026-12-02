-- Prove2me | Theorems.hex_ed.hex_db.Thm_SquareMaximality_ClosedWalk_total_takeWord
-- name    : SquareMaximality.ClosedWalk.total_takeWord
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:33:40.428201+00:00
-- url     : https://prove2.me/theorems/eddb523f-b83a-5982-8d76-b382953633dc
-- title:
--   Closed Walk: total take Word
-- statement:
--   The Closed Walk construction uses the total take Word property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneFirstHit.lean#L99-L101
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneFirstHit.lean#L99-L101

import Definitions.hex_5b.hex_4b.Def_SquareMaximality_ClosedWalk_PlaneReflection
import Definitions.hex_90.hex_3d.Def_SquareMaximality_ClosedWalk_PlaneFirstHit
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.total_takeWord {n t : ℕ} (ω : Word n) (ht : t ≤ n) :
    total (takeWord ω ht) = position ω t := by sorry
