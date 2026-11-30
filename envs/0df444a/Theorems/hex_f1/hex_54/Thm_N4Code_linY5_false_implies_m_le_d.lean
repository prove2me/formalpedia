-- Prove2me | Theorems.hex_f1.hex_54.Thm_N4Code_linY5_false_implies_m_le_d
-- name    : N4Code.linY5_false_implies_m_le_d
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:18:51.148286+00:00
-- url     : https://prove2.me/theorems/f1549e9d-fd8c-48ec-9309-7aaf2647fbfb
-- title:
--   N4 Code: lin Y5 false implies m le d
-- statement:
--   For Y5 with `y t = false` at distance `d`, the parameter `m = (n3+n6−1)/2`
--   satisfies `m ≤ d` (the paper's α⁵(d) = 0 for d < m).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L4335-L4386
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L4335-L4386

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linY5_false_implies_m_le_d {n3 n5 n6 d m : ℕ} (y : Word (n3 + n5 + n6))
    (t : Fin (n3 + n5 + n6)) (hcol : linearCode n3 n5 n6 t = col3) (ht : y t = false)
    (hm : n3 + n6 = 2 * m + 1) (hy : linY5 (linearCode n3 n5 n6) t y)
    (hd : dCode (linearCode n3 n5 n6) y = d) : m ≤ d := by sorry
