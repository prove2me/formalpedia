-- Prove2me | Theorems.hex_e5.hex_30.Thm_N4Code_lin_y_rel_3
-- name    : N4Code.lin_y_rel_3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:59:04.613861+00:00
-- url     : https://prove2.me/theorems/e5306e58-c641-4366-9799-14e12076f07a
-- title:
--   N4 Code: lin y rel 3
-- statement:
--   y ∈ Y3 → d_C(y) = d_P = d_{C'}(y) + 1.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L995-L1017
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L995-L1017

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.lin_y_rel_3 {n : ℕ} (C C' : Code n) (t : Fin n) (hcol : C t = col3)
    (hcol' : C' t = col5) (hsame : ∀ u : Fin n, u ≠ t → C' u = C u)
    {y : Word n} (hy : linY3 C t y) :
    dCode C y = linP C y ∧ dCode C y = dCode C' y + 1 := by sorry
