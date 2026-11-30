-- Prove2me | Theorems.hex_ef.hex_fc.Thm_BN_CP_Pair_weightedLaplacian_apply_of_lt
-- name    : BN.CP.Pair.weightedLaplacian_apply_of_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:54:38.456911+00:00
-- url     : https://prove2.me/theorems/effc3670-4677-491d-a94f-7905e77f2a7d
-- title:
--   Pair: weighted Laplacian apply of lt
-- statement:
--   The Pair construction uses the weighted Laplacian apply of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Pair.lean#L278-L294
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Pair.lean#L278-L294

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Mathlib.Data.Finset.Prod
import Definitions.hex_c3.hex_02.Def_BN_CP_Pair
set_option autoImplicit true
open Matrix
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
set_option linter.unusedSectionVars false
variable [LinearOrder n]

theorem BN.CP.Pair.weightedLaplacian_apply_of_lt (ℓ : n → n → ℝ) {i j : n} (hij : i < j) :
    weightedLaplacian ℓ i j = -ℓ i j := by sorry

alias «BN».«weightedLaplacian_apply_of_lt» := BN.CP.Pair.weightedLaplacian_apply_of_lt
