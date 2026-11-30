-- Prove2me | Theorems.hex_ec.hex_c2.Thm_N4Code_universalBetter_of_equal_right
-- name    : N4Code.universalBetter_of_equal_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:58:47.598944+00:00
-- url     : https://prove2.me/theorems/ecc24a9a-1df2-5bf0-a2bd-8c979119abd1
-- title:
--   N4 Code: universal Better of equal right
-- statement:
--   Universal domination through an equal right-hand side.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2497-L2503
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2497-L2503

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.universalBetter_of_equal_right {n : ℕ} (C₁ C₂ C₃ : Code n)
    (h12 : UniversalBetter C₁ C₂) (h23 : UniversalEqual C₂ C₃) :
    UniversalBetter C₁ C₃ := by sorry
