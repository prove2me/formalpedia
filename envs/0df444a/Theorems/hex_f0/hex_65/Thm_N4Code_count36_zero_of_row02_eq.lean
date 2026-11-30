-- Prove2me | Theorems.hex_f0.hex_65.Thm_N4Code_count36_zero_of_row02_eq
-- name    : N4Code.count36_zero_of_row02_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:58:56.537918+00:00
-- url     : https://prove2.me/theorems/f065cc49-0deb-447b-80ef-6a6b2ee01282
-- title:
--   N4 Code: count36 zero of row02 eq
-- statement:
--   The N4 Code construction uses the count36 zero of row02 eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L1402-L1434
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L1402-L1434

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.count36_zero_of_row02_eq {n : ℕ} (C : Code n)
    (_htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (h : row0 C = row2 C) : count C 3 = 0 ∧ count C 6 = 0 := by sorry
