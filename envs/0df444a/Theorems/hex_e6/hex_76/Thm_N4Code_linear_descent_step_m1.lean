-- Prove2me | Theorems.hex_e6.hex_76.Thm_N4Code_linear_descent_step_m1
-- name    : N4Code.linear_descent_step_m1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:07:10.779569+00:00
-- url     : https://prove2.me/theorems/e6767981-722f-462c-abbe-ac8f0737a3f1
-- title:
--   N4 Code: linear descent step m1
-- statement:
--   `thm:linearopt` (Theorem 2) descent, cases 1-1/1-2: if one of the first two parity
--   patterns holds, the m1 move `(a,b,c) ↦ (a−1,b,c+1)` is strictly better with
--   smaller spread.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7486-L7519
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7486-L7519

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.linear_descent_step_m1 {n a b c : ℕ}
    (hsorted : c ≤ b ∧ b ≤ a) (hsum : a + b + c = n) (hspread : 2 ≤ a - c)
    (hpar : SameParity a b c ∨ SameParity (a + 1) b c) :
    ∃ a' c' : ℕ, ∃ hsum' : a' + b + c' = n,
      max a' (max b c') - min a' (min b c') < a - c ∧
        UniversalStrictBetter (linCode a' b c' hsum') (linCode a b c hsum) := by sorry
