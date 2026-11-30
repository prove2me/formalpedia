-- Prove2me | Theorems.hex_f2.hex_6a.Thm_N4Code_weight04Count_replaced
-- name    : N4Code.weight04Count_replaced
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:58:12.15581+00:00
-- url     : https://prove2.me/theorems/f26aa28e-ca2c-4cd2-952d-4efb3c87f586
-- title:
--   N4 Code: weight04 Count replaced
-- statement:
--   Replacing a type-0 column by type 3 lowers the weight-0/4 count by one.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L640-L665
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L640-L665

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.weight04Count_replaced {n : ℕ} (C : Code n) (t : Fin n) (ht : C t = col0) :
    weight04Count (replaceColumn C t col3) = weight04Count C - 1 := by sorry
