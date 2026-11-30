-- Prove2me | Theorems.hex_f9.hex_a9.Thm_N4Code_hcol_mem_2356_of_16
-- name    : N4Code.hcol_mem_2356_of_16
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:12:14.869233+00:00
-- url     : https://prove2.me/theorems/f9a93096-a83b-40f2-bf52-21e315844f3f
-- title:
--   N4 Code: hcol mem 2356 of 16
-- statement:
--   With |1|=|4|=0, every column of a 1..6-code has type in {2,3,5,6}.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2631-L2642
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2631-L2642

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.hcol_mem_2356_of_16 {n : ℕ} (C : Code n) (h : totalCounts C {1,2,3,4,5,6} = n)
    (hc1 : count C 1 = 0) (hc4 : count C 4 = 0) (t : Fin n) :
    colVal (C t) ∈ ({2,3,5,6} : Finset ℕ) := by sorry
