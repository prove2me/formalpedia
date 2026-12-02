-- Prove2me | Theorems.hex_ec.hex_2b.Thm_SquareMaximality_Windows_intervalComponent_contains_start
-- name    : SquareMaximality.Windows.intervalComponent_contains_start
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:04:33.924656+00:00
-- url     : https://prove2.me/theorems/ec2b5871-ef30-5148-bf39-536c929a46af
-- title:
--   Windows: interval Component contains start
-- statement:
--   The Windows construction uses the interval Component contains start property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Windows.lean#L103-L107
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Windows.lean#L103-L107

import Mathlib
import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Windows

theorem SquareMaximality.Windows.intervalComponent_contains_start {L a : ℕ} {B : Finset ℕ}
    (haL : a ≤ L) (haB : a ∈ B) : a ∈ intervalComponent L B a := by sorry
