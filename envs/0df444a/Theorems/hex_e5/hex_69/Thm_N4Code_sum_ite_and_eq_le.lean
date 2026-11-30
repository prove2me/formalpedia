-- Prove2me | Theorems.hex_e5.hex_69.Thm_N4Code_sum_ite_and_eq_le
-- name    : N4Code.sum_ite_and_eq_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:57:35.160812+00:00
-- url     : https://prove2.me/theorems/e569390d-a08b-4d71-b8f7-46ea8c5bee10
-- title:
--   N4 Code: sum ite and eq le
-- statement:
--   The same indicator identity with an index-independent hypothesis `P`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1170-L1181
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1170-L1181

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.sum_ite_and_eq_le {d B : ℕ} (P : Prop) [Decidable P] (X : ℕ) (hX : 1 ≤ X) :
    (∑ i ∈ Finset.Icc 1 d, if P ∧ X = i then B else 0) = if P ∧ X ≤ d then B else 0 := by sorry
