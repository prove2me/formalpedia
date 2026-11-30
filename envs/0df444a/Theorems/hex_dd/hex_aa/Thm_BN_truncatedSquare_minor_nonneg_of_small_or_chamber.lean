-- Prove2me | Theorems.hex_dd.hex_aa.Thm_BN_truncatedSquare_minor_nonneg_of_small_or_chamber
-- name    : BN.truncatedSquare_minor_nonneg_of_small_or_chamber
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:51.008385+00:00
-- url     : https://prove2.me/theorems/ddaa9356-0133-57dc-9852-b776a49707de
-- title:
--   BN: truncated Square minor nonneg of small or chamber
-- statement:
--   TN13 for increasing selections of length at most three, and for every
--   length in the first-column or unrestricted chambers.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L506-L518
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L506-L518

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

theorem BN.truncatedSquare_minor_nonneg_of_small_or_chamber {r c k : ℕ}
    {a : Fin r → ℝ} {t : Fin c → ℝ} (ha : Monotone a) (ht : Monotone t)
    (I : Fin k → Fin r) (J : Fin k → Fin c)
    (hI : Monotone I) (hJ : Monotone J)
    (h : k ≤ 3 ∨ (∃ _ : NeZero k, t (J 0) ≤ a (I 0)) ∨
      (∃ _ : NeZero k, a (I (finLast k)) ≤ t (J 0))) :
    0 ≤ ((truncatedSquare a t).submatrix I J).det := by sorry
