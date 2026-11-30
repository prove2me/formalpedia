-- Prove2me | Theorems.hex_f5.hex_dd.Thm_N4Code_sum_ite_eq_le
-- name    : N4Code.sum_ite_eq_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:47:39.819233+00:00
-- url     : https://prove2.me/theorems/f5dd3d21-157f-4a7b-96aa-16c193815f01
-- title:
--   N4 Code: sum ite eq le
-- statement:
--   Summing `[X = i]` over `1 ≤ i ≤ d` gives `[X ≤ d]` (for `X ≥ 1`).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1148-L1167
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1148-L1167

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.sum_ite_eq_le {d B X : ℕ} (hX : 1 ≤ X) :
    (∑ i ∈ Finset.Icc 1 d, if X = i then B else 0) = if X ≤ d then B else 0 := by sorry
