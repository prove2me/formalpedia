-- Prove2me | Theorems.hex_f4.hex_f7.Thm_N4Code_linCode_rowDist_mem
-- name    : N4Code.linCode_rowDist_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:56:14.462596+00:00
-- url     : https://prove2.me/theorems/f4f73b15-8743-4e6f-9b4a-6e7c8eebca63
-- title:
--   N4 Code: lin Code row Dist mem
-- statement:
--   Any distinct-row distance of `linCode a b c hsum` is one of a+b, a+c, b+c.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L349-L369
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L349-L369

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linCode_rowDist_mem {n a b c : ℕ} (hsum : a + b + c = n) {i j : Fin 4} (hij : i ≠ j) :
    hammingDist (row (linCode a b c hsum) i) (row (linCode a b c hsum) j) = a + b ∨
    hammingDist (row (linCode a b c hsum) i) (row (linCode a b c hsum) j) = a + c ∨
    hammingDist (row (linCode a b c hsum) i) (row (linCode a b c hsum) j) = b + c := by sorry
