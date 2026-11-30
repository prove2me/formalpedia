-- Prove2me | Theorems.hex_de.hex_03.Thm_N4Code_class1_one_col3_strict_zero
-- name    : N4Code.class1_one_col3_strict_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T21:57:43.113884+00:00
-- url     : https://prove2.me/theorems/de0357c3-e978-495d-960b-ee2f6f6adce5
-- title:
--   N4 Code: class1 one col3 strict zero
-- statement:
--   `thm:11` (Theorem 16) |3| = 0 case: |1| = 1, |3| = 0 (the minimizer) and
--   |5| + |6| ≥ 2 (true for a genuine code with n ≠ 3); replacing the type-1
--   column by `col3` is strictly better.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3083-L3114
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3083-L3114

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.class1_one_col3_strict_zero {n : ℕ} (C : Code n) (t : Fin n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (h1 : count C 1 = 1) (hcol : C t = col1)
    (hpar35 : Even (count C 5) ↔ Even (count C 6))
    (hpar36 : Even (count C 3) ↔ Even (count C 6))
    (hpar53 : Even (count C 5) ↔ Even (count C 3))
    (h35 : count C 3 ≤ count C 5) (h36 : count C 3 ≤ count C 6)
    (htotal : totalCounts C {1, 3, 5, 6} = n)
    (h0 : count C 3 = 0) (hpos56 : 2 ≤ count C 5 + count C 6) :
    UniversalStrictBetter (replaceColumn C t col3) C := by sorry
