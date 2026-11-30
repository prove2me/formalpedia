-- Prove2me | Theorems.hex_e9.hex_99.Thm_N4Code_not_all_odd_ideal_r0a
-- name    : N4Code.not_all_odd_ideal_r0a
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:22:33.361325+00:00
-- url     : https://prove2.me/theorems/e99956c7-cdd6-4845-b519-ccaf1a4984b6
-- title:
--   N4 Code: not all odd ideal r0a
-- statement:
--   The ideal C(k+1,k+1,k−2) never has all of |3|,|5|,|6| odd.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L9475-L9480
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L9475-L9480

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.not_all_odd_ideal_r0a {k : ℕ} (hk : 2 ≤ k) :
    ¬ (Odd (k + 1) ∧ Odd (k + 1) ∧ Odd (k - 2)) := by sorry
