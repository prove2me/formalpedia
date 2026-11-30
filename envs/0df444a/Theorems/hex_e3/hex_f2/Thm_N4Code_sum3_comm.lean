-- Prove2me | Theorems.hex_e3.hex_f2.Thm_N4Code_sum3_comm
-- name    : N4Code.sum3_comm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T21:41:24.494129+00:00
-- url     : https://prove2.me/theorems/e3f20c45-df81-4d2b-ae8f-d90419a7d7d1
-- title:
--   N4 Code: sum3 comm
-- statement:
--   Commute the three inner sums of a triple sum.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1184-L1189
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1184-L1189

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.sum3_comm {s t u : Finset ℕ} (f : ℕ → ℕ → ℕ → ℕ) :
    (∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, f a b c) = ∑ b ∈ t, ∑ c ∈ u, ∑ a ∈ s, f a b c := by sorry
