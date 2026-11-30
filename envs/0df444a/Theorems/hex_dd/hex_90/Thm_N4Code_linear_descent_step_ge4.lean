-- Prove2me | Theorems.hex_dd.hex_90.Thm_N4Code_linear_descent_step_ge4
-- name    : N4Code.linear_descent_step_ge4
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:20:54.649776+00:00
-- url     : https://prove2.me/theorems/dd90823d-efd0-52b4-a78f-ad27ba9e4333
-- title:
--   N4 Code: linear descent step ge4
-- statement:
--   `thm:linearopt` (Theorem 2) descent step for n = 3k and n = 3k+1: every sorted triple
--   with spread ≥ 4 has a strictly better code with smaller spread.  The four
--   parity cases are the same as the n = 3k−1 ones; the stronger spread hypothesis
--   supplies the `cor:linear1` (Corollary 13) bounds directly (no mod-3 argument needed).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7564-L7598
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7564-L7598

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.linear_descent_step_ge4 {n a b c : ℕ}
    (hsorted : c ≤ b ∧ b ≤ a) (hsum : a + b + c = n) (hspread : 4 ≤ a - c) :
    ∃ a' c' : ℕ, ∃ hsum' : a' + b + c' = n,
      max a' (max b c') - min a' (min b c') < a - c ∧
        UniversalStrictBetter (linCode a' b c' hsum') (linCode a b c hsum) := by sorry
