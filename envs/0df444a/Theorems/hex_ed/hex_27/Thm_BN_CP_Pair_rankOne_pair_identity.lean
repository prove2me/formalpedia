-- Prove2me | Theorems.hex_ed.hex_27.Thm_BN_CP_Pair_rankOne_pair_identity
-- name    : BN.CP.Pair.rankOne_pair_identity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:54:14.805168+00:00
-- url     : https://prove2.me/theorems/ed273159-4266-570e-bbc4-b5dfc4064f00
-- title:
--   Pair: rank One pair identity
-- statement:
--   **CP08.** Rank-one pair identity.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Pair.lean#L90-L120
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Pair.lean#L90-L120

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Mathlib.Data.Finset.Prod
import Definitions.hex_c3.hex_02.Def_BN_CP_Pair
set_option autoImplicit true
open Matrix
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
set_option linter.unusedSectionVars false

theorem BN.CP.Pair.rankOne_pair_identity {p : n → ℝ} {i j : n} (hij : i ≠ j)
    (hab : 0 < p i + p j) :
    vecMulVec p p + (p i * p j) • vecMulVec (e i - e j) (e i - e j) =
      (p i / (p i + p j)) • vecMulVec (pairLeft p i j) (pairLeft p i j) +
        (p j / (p i + p j)) • vecMulVec (pairRight p i j) (pairRight p i j) := by sorry

alias «BN».«rankOne_pair_identity» := BN.CP.Pair.rankOne_pair_identity
