-- Prove2me | Theorems.hex_f0.hex_b1.Thm_N4Code_linO_flip35
-- name    : N4Code.linO_flip35
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:03:04.969068+00:00
-- url     : https://prove2.me/theorems/f0b17b3e-1094-4508-a88e-83ba370fe0d8
-- title:
--   N4 Code: lin O flip35
-- statement:
--   flip35 preserves the O-minimum.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3727-L3742
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3727-L3742

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linO_flip35 {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6)) :
    linO (linearCode n3 n5 n6) (flip35 y) = linO (linearCode n3 n5 n6) y := by sorry
