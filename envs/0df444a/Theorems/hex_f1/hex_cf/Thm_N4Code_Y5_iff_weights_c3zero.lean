-- Prove2me | Theorems.hex_f1.hex_cf.Thm_N4Code_Y5_iff_weights_c3zero
-- name    : N4Code.Y5_iff_weights_c3zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:28:14.596381+00:00
-- url     : https://prove2.me/theorems/f1cf0a7a-27e0-4eba-b969-eb448c19bb7b
-- title:
--   N4 Code: Y5 iff weights c3zero
-- statement:
--   `Y5` for a `{1,3,5,6}` code with |3| = 0 and general |1|, in the
--   division-free form of the paper's eq:5yc1–eq:5yc4: eq:5yc2, together with
--   the two inequalities eq:5yc3/eq:5yc4 (after substituting eq:5yc2).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3697-L3786
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3697-L3786

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.Y5_iff_weights_c3zero {n : ℕ} (C : Code n) (t : Fin n) (y : Word n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (hcol : C t = col1) (h3 : count C 3 = 0) :
    Y5 C t y ↔ y t = true ∧
      w_i C 1 y + w_i C 5 y + (count C 6 - w_i C 6 y) =
        (count C 1 - w_i C 1 y) + (count C 5 - w_i C 5 y) + w_i C 6 y + 1 ∧
      count C 6 + 1 ≤ 2 * w_i C 6 y ∧
      2 * w_i C 5 y + 1 ≤ count C 5 := by sorry
