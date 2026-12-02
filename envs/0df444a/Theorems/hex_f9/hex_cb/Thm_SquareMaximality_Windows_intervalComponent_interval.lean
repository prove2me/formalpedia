-- Prove2me | Theorems.hex_f9.hex_cb.Thm_SquareMaximality_Windows_intervalComponent_interval
-- name    : SquareMaximality.Windows.intervalComponent_interval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:04:36.934188+00:00
-- url     : https://prove2.me/theorems/f9cbcec2-e245-5aa2-8b63-ee8cb8fca4bf
-- title:
--   Windows: interval Component interval
-- statement:
--   The Windows construction uses the interval Component interval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Windows.lean#L115-L121
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Windows.lean#L115-L121

import Mathlib
import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Windows

theorem SquareMaximality.Windows.intervalComponent_interval {L a x z : ℕ} {B : Finset ℕ}
    (hz : z ∈ intervalComponent L B a) (hax : a ≤ x) (hxz : x ≤ z) :
    x ∈ intervalComponent L B a := by sorry
