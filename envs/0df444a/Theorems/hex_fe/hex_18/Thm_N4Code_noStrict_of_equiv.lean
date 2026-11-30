-- Prove2me | Theorems.hex_fe.hex_18.Thm_N4Code_noStrict_of_equiv
-- name    : N4Code.noStrict_of_equiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:05:29.258103+00:00
-- url     : https://prove2.me/theorems/fe18b132-3dac-4d5e-9dd2-a83a35592629
-- title:
--   N4 Code: no Strict of equiv
-- statement:
--   "No strictly better code" transports across equivalent codes.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4608-L4616
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4608-L4616

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.noStrict_of_equiv {n : ℕ} {C Ct : Code n}
    (hnoStrict : ∀ D : Code n, UniversalStrictBetter D C → False)
    (hEq : Equivalent C Ct) : ∀ D : Code n, UniversalStrictBetter D Ct → False := by sorry
