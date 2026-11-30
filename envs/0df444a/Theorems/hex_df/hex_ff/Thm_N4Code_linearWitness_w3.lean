-- Prove2me | Theorems.hex_df.hex_ff.Thm_N4Code_linearWitness_w3
-- name    : N4Code.linearWitness_w3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:06:11.89182+00:00
-- url     : https://prove2.me/theorems/dfff5afa-6b1a-5235-aba0-9509e6027ef8
-- title:
--   N4 Code: linear Witness w3
-- statement:
--   The witness has exactly `a` ones on the type-3 columns.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3126-L3147
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3126-L3147

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linearWitness_w3 {n3 n5 n6 : ℕ} {a b c : ℕ} (ha : a ≤ n3) :
    w_i (linearCode n3 n5 n6) 3 (linearWitness (n3 := n3) (n5 := n5) (n6 := n6) a b c) = a := by sorry
