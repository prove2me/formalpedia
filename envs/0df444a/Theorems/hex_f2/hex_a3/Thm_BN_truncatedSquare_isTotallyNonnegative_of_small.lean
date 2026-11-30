-- Prove2me | Theorems.hex_f2.hex_a3.Thm_BN_truncatedSquare_isTotallyNonnegative_of_small
-- name    : BN.truncatedSquare_isTotallyNonnegative_of_small
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:06:14.456369+00:00
-- url     : https://prove2.me/theorems/f2a3cb9b-6902-582e-8065-6f7ab77a3a16
-- title:
--   BN: truncated Square is Totally Nonnegative of small
-- statement:
--   The BN construction uses the truncated Square is Totally Nonnegative of small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L520-L527
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L520-L527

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

theorem BN.truncatedSquare_isTotallyNonnegative_of_small {r c : ℕ}
    {a : Fin r → ℝ} {t : Fin c → ℝ} (ha : Monotone a) (ht : Monotone t) :
    ∀ _k ≤ 3, ∀ I : Fin _k → Fin r, ∀ J : Fin _k → Fin c,
      StrictMono I → StrictMono J →
        0 ≤ ((truncatedSquare a t).submatrix I J).det := by sorry
