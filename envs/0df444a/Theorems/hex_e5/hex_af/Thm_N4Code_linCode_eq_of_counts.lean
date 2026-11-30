-- Prove2me | Theorems.hex_e5.hex_af.Thm_N4Code_linCode_eq_of_counts
-- name    : N4Code.linCode_eq_of_counts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:03:17.831956+00:00
-- url     : https://prove2.me/theorems/e5affa14-bc69-47ef-977c-c88d31e39ff7
-- title:
--   N4 Code: lin Code eq of counts
-- statement:
--   `linCode` with equal counts is the same code (the length proofs are
--   proof-irrelevant).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7742-L7748
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7742-L7748

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.linCode_eq_of_counts {n : ℕ} {a b c x y z : ℕ} (ha : a = x) (hb : b = y) (hc : c = z)
    (hsum : a + b + c = n) (hsum' : x + y + z = n) :
    linCode a b c hsum = linCode x y z hsum' := by sorry
