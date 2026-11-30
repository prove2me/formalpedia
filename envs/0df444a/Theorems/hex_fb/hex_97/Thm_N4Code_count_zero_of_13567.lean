-- Prove2me | Theorems.hex_fb.hex_97.Thm_N4Code_count_zero_of_13567
-- name    : N4Code.count_zero_of_13567
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:58:49.307937+00:00
-- url     : https://prove2.me/theorems/fb97b4d0-f7f5-535b-85cc-6783126d7caa
-- title:
--   N4 Code: count zero of 13567
-- statement:
--   A {1,3,5,6,7}-code has no type-0 columns.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L1103-L1115
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L1103-L1115

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.count_zero_of_13567 {n : ℕ} (C : Code n) (h : totalCounts C {1, 3, 5, 6, 7} = n) :
    count C 0 = 0 := by sorry
