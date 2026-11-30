-- Prove2me | Theorems.hex_f0.hex_f2.Thm_N4Code_replace_3_5_eq
-- name    : N4Code.replace_3_5_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:59:04.771025+00:00
-- url     : https://prove2.me/theorems/f0f2230d-5268-5488-b0e0-1f597cb3dd2a
-- title:
--   N4 Code: replace 3 5 eq
-- statement:
--   C' is exactly the replacement of column t by type 5.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L907-L911
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L907-L911

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.replace_3_5_eq {n : ℕ} (C C' : Code n) (t : Fin n) (hcol' : C' t = col5)
    (hsame : ∀ u : Fin n, u ≠ t → C' u = C u) :
    C' = replaceColumn C t col5 := by sorry
