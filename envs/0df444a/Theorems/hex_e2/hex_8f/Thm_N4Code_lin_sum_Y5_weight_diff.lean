-- Prove2me | Theorems.hex_e2.hex_8f.Thm_N4Code_lin_sum_Y5_weight_diff
-- name    : N4Code.lin_sum_Y5_weight_diff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:19:17.904264+00:00
-- url     : https://prove2.me/theorems/e28f686a-d126-5b29-ba5b-7d7c27e2abe0
-- title:
--   N4 Code: lin sum Y5 weight diff
-- statement:
--   The Y5 part of the λ-difference, factored (paper `the:1` (Theorem 20)).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L4651-L4674
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L4651-L4674

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.lin_sum_Y5_weight_diff {n : ℕ} (C C' : Code n) (t : Fin n) (hcol : C t = col3)
    (hcol' : C' t = col5) (hsame : ∀ u : Fin n, u ≠ t → C' u = C u)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    (∑ y ∈ Finset.univ.filter (linY5 C t),
        (weight n ε (dCode C y + 1) - weight n ε (dCode C y))) =
      -((1 - ε) ^ n * (1 - ε / (1 - ε)) *
          ∑ y ∈ Finset.univ.filter (linY5 C t), (ε / (1 - ε)) ^ (dCode C y)) := by sorry
