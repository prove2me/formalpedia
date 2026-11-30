-- Prove2me | Theorems.hex_e6.hex_2d.Thm_N4Code_argminType_eq_col5
-- name    : N4Code.argminType_eq_col5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:40:17.480693+00:00
-- url     : https://prove2.me/theorems/e62ddb62-74ac-4a83-9463-65bcb368baa7
-- title:
--   N4 Code: argmin Type eq col5
-- statement:
--   When type 5 is the strict minimizer, `argminType` picks `col5`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L893-L896
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L893-L896

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.argminType_eq_col5 {n : ℕ} (C : Code n)
    (h : ¬ (count C 3 ≤ count C 5 ∧ count C 3 ≤ count C 6)) (h5 : count C 5 ≤ count C 6) :
    argminType C = col5 := by sorry
