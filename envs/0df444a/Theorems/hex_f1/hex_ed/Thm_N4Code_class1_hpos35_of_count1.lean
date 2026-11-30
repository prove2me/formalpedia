-- Prove2me | Theorems.hex_f1.hex_ed.Thm_N4Code_class1_hpos35_of_count1
-- name    : N4Code.class1_hpos35_of_count1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:26:07.257711+00:00
-- url     : https://prove2.me/theorems/f1ed54d5-58a7-4fbc-b499-6701c39f694f
-- title:
--   N4 Code: class1 hpos35 of count1
-- statement:
--   With |5| > |6|, |3| + |5| ≥ 2: |3| = 0 and |5| = 1 (forced by
--   |6| < |5| ≤ 1) would have opposite parities.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3600-L3610
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3600-L3610

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.class1_hpos35_of_count1 {n : ℕ} (C : Code n)
    (hpar53 : Even (count C 5) ↔ Even (count C 3))
    (h65 : count C 6 < count C 5) :
    2 ≤ count C 3 + count C 5 := by sorry
