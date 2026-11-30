-- Prove2me | Theorems.hex_f7.hex_1c.Thm_N4Code_count_swap36Code_six
-- name    : N4Code.count_swap36Code_six
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T20:59:07.146988+00:00
-- url     : https://prove2.me/theorems/f71c5f66-fead-4b40-9fcc-c0615281ff6f
-- title:
--   N4 Code: count swap36 Code six
-- statement:
--   The 3↔6 swap sends type-6 columns to type-3 ones, so |6|̃ = |3|.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3424-L3429
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3424-L3429

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.count_swap36Code_six {n : ℕ} (C : Code n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6) :
    count (swap36Code C) 6 = count C 3 := by sorry
