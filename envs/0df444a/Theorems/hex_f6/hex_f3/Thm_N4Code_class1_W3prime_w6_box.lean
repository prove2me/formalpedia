-- Prove2me | Theorems.hex_f6.hex_f3.Thm_N4Code_class1_W3prime_w6_box
-- name    : N4Code.class1_W3prime_w6_box
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:38:35.037575+00:00
-- url     : https://prove2.me/theorems/f6f31e8f-0805-40c1-bb18-6aecd1df524d
-- title:
--   N4 Code: class1 W3prime w6 box
-- statement:
--   Step 4 of `W5 ⊆ W3'`: the `w6` box bounds
--   `(|6|-|3|)/2 ≤ w6 ≤ (|3|+|6|)/2` (division-free), from the step-2 window.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1068-L1072
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1068-L1072

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.class1_W3prime_w6_box {n : ℕ} (C : Code n) (w6 : ℕ)
    (hlo : count C 6 + 2 ≤ count C 3 + 2 * w6)
    (hhi : 2 * w6 + 2 ≤ count C 3 + count C 6) :
    count C 6 ≤ 2 * w6 + count C 3 ∧ 2 * w6 ≤ count C 3 + count C 6 := by sorry
