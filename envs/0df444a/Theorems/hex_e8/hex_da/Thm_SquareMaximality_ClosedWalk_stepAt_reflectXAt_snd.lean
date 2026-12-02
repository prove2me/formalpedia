-- Prove2me | Theorems.hex_e8.hex_da.Thm_SquareMaximality_ClosedWalk_stepAt_reflectXAt_snd
-- name    : SquareMaximality.ClosedWalk.stepAt_reflectXAt_snd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:30:45.957855+00:00
-- url     : https://prove2.me/theorems/e8dabd2b-a582-5a22-af07-0e961308d09e
-- title:
--   Closed Walk: step At reflect XAt snd
-- statement:
--   The Closed Walk construction uses the step At reflect XAt snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneReflection.lean#L53-L59
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneReflection.lean#L53-L59

import Definitions.hex_4f.hex_f0.Def_SquareMaximality_ClosedWalk_Span
import Definitions.hex_5b.hex_4b.Def_SquareMaximality_ClosedWalk_PlaneReflection
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.stepAt_reflectXAt_snd {n σ j : ℕ} (ω : Word n) :
    (stepAt (reflectXAt σ ω) j).2 = (stepAt ω j).2 := by sorry
