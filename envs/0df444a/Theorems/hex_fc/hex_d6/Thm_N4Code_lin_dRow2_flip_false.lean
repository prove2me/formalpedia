-- Prove2me | Theorems.hex_fc.hex_d6.Thm_N4Code_lin_dRow2_flip_false
-- name    : N4Code.lin_dRow2_flip_false
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:59:30.475543+00:00
-- url     : https://prove2.me/theorems/fcd610c7-ff15-466d-8775-7556eb98d252
-- title:
--   N4 Code: lin d Row2 flip false
-- statement:
--   Flipping a type-3 column with `y t = false` decreases row-3 distance.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L1289-L1304
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L1289-L1304

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.lin_dRow2_flip_false {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6))
    (t : Fin (n3 + n5 + n6)) (hcol : linearCode n3 n5 n6 t = col3) (ht : y t = false) :
    dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ (flipBit t y) + 1 =
      dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y := by sorry
