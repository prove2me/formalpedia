-- Prove2me | Theorems.hex_e8.hex_ba.Thm_SquareMaximality_ClosedWalk_total_reflectXAt_snd
-- name    : SquareMaximality.ClosedWalk.total_reflectXAt_snd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:31:04.365748+00:00
-- url     : https://prove2.me/theorems/e8ba23ca-083c-54a1-8899-f62ea75a570e
-- title:
--   Closed Walk: total reflect XAt snd
-- statement:
--   Vertical endpoint is unchanged by horizontal reflection.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneReflection.lean#L113-L123
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneReflection.lean#L113-L123

import Definitions.hex_4f.hex_f0.Def_SquareMaximality_ClosedWalk_Span
import Definitions.hex_5b.hex_4b.Def_SquareMaximality_ClosedWalk_PlaneReflection
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.total_reflectXAt_snd {n σ : ℕ} (ω : Word n) :
    (total (reflectXAt σ ω)).2 = (total ω).2 := by sorry
