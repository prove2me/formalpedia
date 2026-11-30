-- Prove2me | Theorems.hex_f7.hex_d4.Thm_N4Code_linY3_implies_same_parity_5_6
-- name    : N4Code.linY3_implies_same_parity_5_6
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:17:48.23823+00:00
-- url     : https://prove2.me/theorems/f7d44855-4516-4bba-b02d-cef772718511
-- title:
--   N4 Code: lin Y3 implies same parity 5 6
-- statement:
--   Y3 forces n5 and n6 to have the same parity.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3001-L3010
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3001-L3010

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linY3_implies_same_parity_5_6 {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6))
    (t : Fin (n3 + n5 + n6)) (hcol : linearCode n3 n5 n6 t = col3)
    (hy : linY3 (linearCode n3 n5 n6) t y) :
    (Even n5 ↔ Even n6) := by sorry
