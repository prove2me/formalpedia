-- Prove2me | Theorems.hex_ee.hex_be.Thm_N4Code_class3_of_cond3
-- name    : N4Code.class3_of_cond3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:15:36.422742+00:00
-- url     : https://prove2.me/theorems/eebebfa9-02a6-4e73-bc34-b5fb723986fd
-- title:
--   N4 Code: class3 of cond3
-- statement:
--   `lm:all` (Lemma 15) Case-1 (iii): |1|=1, |6|=0, odd |3|,|5| makes the code equivalent
--   to a Class-III-b code (via `swapRows01Code`; paper §III-D, Proof of Lemma 15,
--   p. 148: "[iii)] |1|=1, |6|=0, |3| and |5| are odd.  Otherwise, C is equivalent
--   to Class-II-b").
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4455-L4485
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4455-L4485

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.class3_of_cond3 {n : ℕ} (C : Code n) (h07 : Columns07 C)
    (htot : totalCounts C {1,3,5,6} = n)
    (h1 : count C 1 = 1) (h6 : count C 6 = 0)
    (h3o : Odd (count C 3)) (h5o : Odd (count C 5)) :
    ∃ C' : Code n, Equivalent C C' ∧ ClassIII C' := by sorry
