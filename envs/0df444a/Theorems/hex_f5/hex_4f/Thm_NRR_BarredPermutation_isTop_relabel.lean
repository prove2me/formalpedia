-- Prove2me | Theorems.hex_f5.hex_4f.Thm_NRR_BarredPermutation_isTop_relabel
-- name    : NRR.BarredPermutation.isTop_relabel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:09:10.677923+00:00
-- url     : https://prove2.me/theorems/f54ff55b-77c5-5963-9615-74cf92dda2a8
-- title:
--   Barred Permutation: is Top relabel
-- statement:
--   The Barred Permutation construction uses the is Top relabel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/BarredPermutation.lean#L127-L130
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/BarredPermutation.lean#L127-L130

import Mathlib
import Definitions.hex_90.hex_44.Def_NRR_PrimeModel_PrimeSymmetry
import Definitions.hex_c1.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_BarredPermutation
set_option autoImplicit true
open NRR
open scoped BigOperators
variable {p : ℕ}
open NRR.BarredPermutation

theorem NRR.BarredPermutation.isTop_relabel
    (σ : Equiv.Perm (Fin p)) (c : BarredPermutation p) :
    (c.relabel σ).IsTop ↔ c.IsTop := by sorry
