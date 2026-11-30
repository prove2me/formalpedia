-- Prove2me | Theorems.hex_e2.hex_4b.Thm_N4Code_linear_opt_r1_triple
-- name    : N4Code.linear_opt_r1_triple
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:22:50.597369+00:00
-- url     : https://prove2.me/theorems/e24b5018-5b0d-46b5-b766-21685d7773d4
-- title:
--   N4 Code: linear opt r1 triple
-- statement:
--   `thm:linearopt` (Theorem 2) engine for n = 3k+1: both ideals C(k+1,k,k) and
--   C(k+2,k,k−1) strictly dominate every linear code with only types 3,5,6 that
--   is not equivalent to either (strong induction on the spread).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L10457-L10500
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L10457-L10500

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.linear_opt_r1_triple {k n : ℕ} (hk : 1 ≤ k) (hn : n = k + 1 + k + k) :
    ∀ a b c : ℕ, ∀ hsum : a + b + c = n,
      ¬ Equivalent (linCode (k + 1) k k (by omega)) (linCode a b c hsum) →
      ¬ Equivalent (linCode (k + 2) k (k - 1) (by omega)) (linCode a b c hsum) →
        UniversalStrictBetter (linCode (k + 1) k k (by omega)) (linCode a b c hsum) ∧
        UniversalStrictBetter (linCode (k + 2) k (k - 1) (by omega)) (linCode a b c hsum) := by sorry
