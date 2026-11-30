-- Prove2me | Theorems.hex_ed.hex_31.Thm_N4Code_linY3_weights_true
-- name    : N4Code.linY3_weights_true
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:00:38.832107+00:00
-- url     : https://prove2.me/theorems/ed319f56-03c5-5bee-8545-4e03eca9ac61
-- title:
--   N4 Code: lin Y3 weights true
-- statement:
--   Y3 for `y t = true`: `d1 = d2 = dCode` and `d3, d4 ≥ d1` (paper eq. cli4).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L1325-L1375
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L1325-L1375

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linY3_weights_true {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6))
    (t : Fin (n3 + n5 + n6)) (hcol : linearCode n3 n5 n6 t = col3) (ht : y t = true)
    (he0 : dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y =
      dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ y)
    (he2 : dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y ≤
      dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y)
    (he3 : dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y ≤
      dRow (linearCode n3 n5 n6) ⟨3, by decide⟩ y) :
    linY3 (linearCode n3 n5 n6) t y := by sorry
