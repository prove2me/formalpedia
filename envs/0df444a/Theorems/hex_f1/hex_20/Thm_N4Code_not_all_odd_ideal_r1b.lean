-- Prove2me | Theorems.hex_f1.hex_20.Thm_N4Code_not_all_odd_ideal_r1b
-- name    : N4Code.not_all_odd_ideal_r1b
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:22:40.965868+00:00
-- url     : https://prove2.me/theorems/f1209008-99e3-465f-a6ae-caf80e3a8346
-- title:
--   N4 Code: not all odd ideal r1b
-- statement:
--   The ideal C(k+2,k,k−1) never has all of |3|,|5|,|6| odd.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L9499-L9504
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L9499-L9504

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.not_all_odd_ideal_r1b {k : ℕ} (hk : 1 ≤ k) :
    ¬ (Odd (k + 2) ∧ Odd k ∧ Odd (k - 1)) := by sorry
