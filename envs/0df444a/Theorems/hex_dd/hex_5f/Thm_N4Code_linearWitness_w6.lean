-- Prove2me | Theorems.hex_dd.hex_5f.Thm_N4Code_linearWitness_w6
-- name    : N4Code.linearWitness_w6
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:06:10.96549+00:00
-- url     : https://prove2.me/theorems/dd5fa1e7-a6d7-5ce3-bc2f-1d14b483a57d
-- title:
--   N4 Code: linear Witness w6
-- statement:
--   The witness has exactly `c` ones on the type-6 columns.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3204-L3254
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3204-L3254

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linearWitness_w6 {n3 n5 n6 : ℕ} {a b c : ℕ} (ha : a ≤ n3) (hb : b ≤ n5)
    (hc : c ≤ n6) :
    w_i (linearCode n3 n5 n6) 6 (linearWitness (n3 := n3) (n5 := n5) (n6 := n6) a b c) = c := by sorry
