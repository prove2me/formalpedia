-- Prove2me | Theorems.hex_f9.hex_d7.Thm_N4Code_linY5_false_relations
-- name    : N4Code.linY5_false_relations
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:05:47.475391+00:00
-- url     : https://prove2.me/theorems/f9d73b1c-a43f-4c46-9869-77c4078dc0d8
-- title:
--   N4 Code: lin Y5 false relations
-- statement:
--   The full distance relations for Y5 with `y t = false` (eq. cli6):
--   `d1 + 1 = d3` and `d1 + 1 ≤ d2`, `d1 + 2 ≤ d4` (row labels 0..3).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L1888-L1995
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L1888-L1995

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linY5_false_relations {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6))
    (t : Fin (n3 + n5 + n6)) (hcol : linearCode n3 n5 n6 t = col3) (ht : y t = false)
    (hy : linY5 (linearCode n3 n5 n6) t y) :
    dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y + 1 =
        dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y ∧
      dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y + 1 ≤
        dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ y ∧
      dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y + 2 ≤
        dRow (linearCode n3 n5 n6) ⟨3, by decide⟩ y := by sorry
