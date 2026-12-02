-- Prove2me | Theorems.hex_f3.hex_a7.Thm_SquareMaximality_ClosedWalk_oneStepAt_takeOne
-- name    : SquareMaximality.ClosedWalk.oneStepAt_takeOne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:31:41.193962+00:00
-- url     : https://prove2.me/theorems/f3a7870e-4a2a-4cd8-a860-d55b227f253e
-- title:
--   Closed Walk: one Step At take One
-- statement:
--   The Closed Walk construction uses the one Step At take One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Span.lean#L22-L24
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Span.lean#L22-L24

import Definitions.hex_dc.hex_7a.Def_SquareMaximality_ClosedWalk_Marked
import Definitions.hex_4f.hex_f0.Def_SquareMaximality_ClosedWalk_Span
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.oneStepAt_takeOne {n t j : ℕ} (γ : OneWord n) (ht : t ≤ n) (hj : j < t) :
    oneStepAt (takeOne γ ht) j = oneStepAt γ j := by sorry
