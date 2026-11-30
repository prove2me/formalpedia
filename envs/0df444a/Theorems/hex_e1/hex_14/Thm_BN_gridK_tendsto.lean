-- Prove2me | Theorems.hex_e1.hex_14.Thm_BN_gridK_tendsto
-- name    : BN.gridK_tendsto
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:30:54.67187+00:00
-- url     : https://prove2.me/theorems/e114e90e-2d20-4915-95b9-575ed44d75b8
-- title:
--   BN: grid K tendsto
-- statement:
--   The BN construction uses the grid K tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L1496-L1522
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L1496-L1522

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
open Finset Filter Metric
noncomputable section

theorem BN.gridK_tendsto {r c : ℕ} (hr : 0 < r) (a : Fin r → ℝ) (t : Fin c → ℝ)
    (i : Fin r) (j : Fin c) :
    Tendsto (fun n : ℕ => gridK hr a t (n + 1) i j) atTop
      (nhds (2⁻¹ * truncatedSquare a t i j)) := by sorry
