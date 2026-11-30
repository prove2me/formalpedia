-- Prove2me | Theorems.hex_e1.hex_1f.Thm_N4Code_count_swap36Code_three
-- name    : N4Code.count_swap36Code_three
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T20:57:27.766623+00:00
-- url     : https://prove2.me/theorems/e11f959c-3daf-458d-aa64-44a9e436010f
-- title:
--   N4 Code: count swap36 Code three
-- statement:
--   The 3↔6 swap sends type-3 columns to type-6 ones, so |3|̃ = |6|.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3408-L3413
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3408-L3413

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.count_swap36Code_three {n : ℕ} (C : Code n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6) :
    count (swap36Code C) 3 = count C 6 := by sorry
