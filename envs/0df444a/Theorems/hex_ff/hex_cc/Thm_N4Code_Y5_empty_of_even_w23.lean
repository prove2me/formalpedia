-- Prove2me | Theorems.hex_ff.hex_cc.Thm_N4Code_Y5_empty_of_even_w23
-- name    : N4Code.Y5_empty_of_even_w23
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:57:16.829048+00:00
-- url     : https://prove2.me/theorems/ffccd321-cad8-4e05-b9a4-66de514d29e0
-- title:
--   N4 Code: Y5 empty of even w23
-- statement:
--   `thm:even` (Theorem 8) comparison part: w(c₃⊕c₄) even ⇒ Y5 = ∅ (paper §IV-D,
--   Proof of Theorem 8, p. 154).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L694-L708
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L694-L708

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.Y5_empty_of_even_w23 {n : ℕ} (C : Code n) (t : Fin n) (hcol : C t = col1)
    (heven : Even (hammingDist (row2 C) (row3 C))) :
    ∀ y : Word n, ¬ Y5 C t y := by sorry
