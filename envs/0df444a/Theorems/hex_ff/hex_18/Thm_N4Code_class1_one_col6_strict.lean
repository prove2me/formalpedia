-- Prove2me | Theorems.hex_ff.hex_18.Thm_N4Code_class1_one_col6_strict
-- name    : N4Code.class1_one_col6_strict
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:24:21.306738+00:00
-- url     : https://prove2.me/theorems/ff184196-1f87-408c-a8b1-76fe2bcb12dd
-- title:
--   N4 Code: class1 one col6 strict
-- statement:
--   `thm:11` (Theorem 16) argmin = col6 reduction: when |6| is the minimizer, the 3↔6
--   code equivalence (`Equivalent_swap36Code`) reduces the comparison to the
--   |3| = min case on the swapped code.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3488-L3530
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3488-L3530

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.class1_one_col6_strict {n : ℕ} (C : Code n) (t : Fin n)
    (h : ClassI C)
    (h1 : count C 1 = 1) (hcol : C t = col1)
    (h36 : count C 6 ≤ count C 3) (h56 : count C 6 ≤ count C 5)
    (hpos35 : 2 ≤ count C 3 + count C 5) :
    UniversalStrictBetter (replaceColumn C t col6) C := by sorry
