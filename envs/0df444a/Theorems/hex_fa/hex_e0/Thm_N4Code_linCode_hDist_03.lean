-- Prove2me | Theorems.hex_fa.hex_e0.Thm_N4Code_linCode_hDist_03
-- name    : N4Code.linCode_hDist_03
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:21:32.093233+00:00
-- url     : https://prove2.me/theorems/fae04cb4-8a3d-4c5a-b9a3-4a41509ad24b
-- title:
--   N4 Code: lin Code h Dist 03
-- statement:
--   Pairwise row distances of `linCode a b c hsum`: rows 1,4 (d03 = a+b).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L179-L184
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L179-L184

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linCode_hDist_03 {n : ℕ} {a b c : ℕ} (hsum : a + b + c = n) :
    hammingDist (row (linCode a b c hsum) ⟨0, by decide⟩) (row (linCode a b c hsum) ⟨3, by decide⟩) = a + b := by sorry
