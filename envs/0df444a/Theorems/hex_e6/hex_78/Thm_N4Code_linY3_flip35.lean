-- Prove2me | Theorems.hex_e6.hex_78.Thm_N4Code_linY3_flip35
-- name    : N4Code.linY3_flip35
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:18:47.999916+00:00
-- url     : https://prove2.me/theorems/e6785143-0238-59e4-bddc-04f2cce0b799
-- title:
--   N4 Code: lin Y3 flip35
-- statement:
--   flip35 preserves membership in Y3.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3779-L3783
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3779-L3783

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linY3_flip35 {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6))
    (t : Fin (n3 + n5 + n6)) (ht : t.val < n3 + n5) :
    linY3 (linearCode n3 n5 n6) t (flip35 y) ↔ linY3 (linearCode n3 n5 n6) t y := by sorry
