-- Prove2me | Theorems.hex_fd.hex_19.Thm_N4Code_linear_opt_r2_triple
-- name    : N4Code.linear_opt_r2_triple
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:21:43.80293+00:00
-- url     : https://prove2.me/theorems/fd196676-3323-4de9-89af-dbfb86897555
-- title:
--   N4 Code: linear opt r2 triple
-- statement:
--   `thm:linearopt` (Theorem 2) engine for n = 3k−1: the ideal C(k,k,k−1) strictly
--   dominates every non-equivalent linear code with only types 3, 5, 6 (strong
--   induction on the spread).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8158-L8206
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8158-L8206

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.linear_opt_r2_triple {k n : ℕ} (hk : 1 ≤ k) (hn : n = k + k + (k - 1)) :
    ∀ a b c : ℕ, ∀ hsum : a + b + c = n,
      ¬ Equivalent (linCode k k (k - 1) (by omega)) (linCode a b c hsum) →
        UniversalStrictBetter (linCode k k (k - 1) (by omega)) (linCode a b c hsum) := by sorry
