-- Prove2me | Theorems.hex_fd.hex_27.Thm_N4Code_row03_ne_of_types1356
-- name    : N4Code.row03_ne_of_types1356
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:05.955052+00:00
-- url     : https://prove2.me/theorems/fd274486-8340-49f6-9332-9d9a2bc4c8da
-- title:
--   N4 Code: row03 ne of types1356
-- statement:
--   Rows 0 and 3 of a {1,3,5,6}-code with a type-1 column are distinct.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L1475-L1491
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L1475-L1491

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.row03_ne_of_types1356 {n : ℕ} (C : Code n)
    (_htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6) (h1 : 1 ≤ count C 1) :
    row0 C ≠ row3 C := by sorry
