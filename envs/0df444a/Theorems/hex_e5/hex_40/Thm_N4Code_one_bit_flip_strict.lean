-- Prove2me | Theorems.hex_e5.hex_40.Thm_N4Code_one_bit_flip_strict
-- name    : N4Code.one_bit_flip_strict
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:04:15.057401+00:00
-- url     : https://prove2.me/theorems/e540c50c-11d0-5234-a0d9-c2dbcaf53a98
-- title:
--   N4 Code: one bit flip strict
-- statement:
--   `thm:even` (Theorem 8) strict version: a Y3 word makes the 1→3 flip strictly better at
--   every crossover probability.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1995-L2038
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1995-L2038

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.one_bit_flip_strict {n : ℕ} (C C' : Code n) (t : Fin n)
    (hcol : C t = col1) (hcol' : C' t = col3)
    (hsame : ∀ u : Fin n, u ≠ t → C' u = C u)
    (heven : Even (hammingDist (row2 C) (row3 C)))
    (hY3 : ∃ y : Word n, Y3 C t y) :
    UniversalStrictBetter C' C := by sorry
