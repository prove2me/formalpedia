-- Prove2me | Theorems.hex_e3.hex_2e.Thm_N4Code_linear_opt_residue2
-- name    : N4Code.linear_opt_residue2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:46:46.390143+00:00
-- url     : https://prove2.me/theorems/e32e50bb-cb81-5e75-8978-56b8beaf29b5
-- title:
--   N4 Code: linear opt residue2
-- statement:
--   Theorem `thm:linearopt` (Theorem 2), n = 3k−1: C(k,k,k−1) strictly dominates every
--   non-equivalent linear code.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L9809-L9881
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L9809-L9881

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.linear_opt_residue2 {k : ℕ} (hk : k ≥ 1) :
    ∀ D : Code (k + k + (k - 1)), IsLinear D →
      ¬ Equivalent (linearCode k k (k - 1)) D →
        UniversalStrictBetter (linearCode k k (k - 1)) D := by sorry
