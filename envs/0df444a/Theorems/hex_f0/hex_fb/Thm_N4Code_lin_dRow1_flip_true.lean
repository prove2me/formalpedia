-- Prove2me | Theorems.hex_f0.hex_fb.Thm_N4Code_lin_dRow1_flip_true
-- name    : N4Code.lin_dRow1_flip_true
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:02:49.706801+00:00
-- url     : https://prove2.me/theorems/f0fbc930-c0fb-5e4a-8833-e2d023cf6407
-- title:
--   N4 Code: lin d Row1 flip true
-- statement:
--   Flipping a type-3 column with `y t = true` decreases row-2 distance.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L1162-L1171
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L1162-L1171

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.lin_dRow1_flip_true {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6))
    (t : Fin (n3 + n5 + n6)) (hcol : linearCode n3 n5 n6 t = col3) (ht : y t = true) :
    dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ (flipBit t y) + 1 =
      dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ y := by sorry
