-- Prove2me | Theorems.hex_e8.hex_67.Thm_BN_truncatedSquare_block_zero_of_le
-- name    : BN.truncatedSquare_block_zero_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:37:13.821382+00:00
-- url     : https://prove2.me/theorems/e867f2bf-2cad-49cf-a314-a85b2b45d243
-- title:
--   BN: truncated Square block zero of le
-- statement:
--   The BN construction uses the truncated Square block zero of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L316-L321
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L316-L321

import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
set_option autoImplicit true
open BN
open Matrix
variable {ι κ : Type*}

theorem BN.truncatedSquare_block_zero_of_le {k : ℕ} {a t : Fin k → ℝ}
    (ha : Monotone a) (ht : Monotone t) {s j0 i j : Fin k}
    (hj0 : t j0 ≤ a s) (hi : s ≤ i) (hj : j ≤ j0) :
    truncatedSquare a t i j = 0 := by sorry
