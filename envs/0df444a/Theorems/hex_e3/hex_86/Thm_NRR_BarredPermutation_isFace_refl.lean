-- Prove2me | Theorems.hex_e3.hex_86.Thm_NRR_BarredPermutation_isFace_refl
-- name    : NRR.BarredPermutation.isFace_refl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:10:55.19454+00:00
-- url     : https://prove2.me/theorems/e386a817-5f75-5dd9-8280-e9fe4af1c641
-- title:
--   Barred Permutation: is Face refl
-- statement:
--   The Barred Permutation construction uses the is Face refl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/BarredPermutation.lean#L150-L156
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/BarredPermutation.lean#L150-L156

import Mathlib
import Definitions.hex_90.hex_44.Def_NRR_PrimeModel_PrimeSymmetry
import Definitions.hex_c1.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_BarredPermutation
set_option autoImplicit true
open NRR
open scoped BigOperators
variable {p : ℕ}
open NRR.BarredPermutation

theorem NRR.BarredPermutation.isFace_refl (a : BarredPermutation p) :
    a.IsFace a := by sorry
