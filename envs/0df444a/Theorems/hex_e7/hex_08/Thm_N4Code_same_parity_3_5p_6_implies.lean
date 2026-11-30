-- Prove2me | Theorems.hex_e7.hex_08.Thm_N4Code_same_parity_3_5p_6_implies
-- name    : N4Code.same_parity_3_5p_6_implies
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:18:31.038105+00:00
-- url     : https://prove2.me/theorems/e708f303-7503-4ed4-97c3-adeef5199518
-- title:
--   N4 Code: same parity 3 5p 6 implies
-- statement:
--   `SameParity n3 (n5+1) n6` forces n3 ~ n6 and n5 !~ n6.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3393-L3411
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3393-L3411

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.same_parity_3_5p_6_implies {n3 n5 n6 : ℕ} (h : SameParity n3 (n5 + 1) n6) :
    (Even n3 ↔ Even n6) ∧ Odd (n5 + n6) := by sorry
