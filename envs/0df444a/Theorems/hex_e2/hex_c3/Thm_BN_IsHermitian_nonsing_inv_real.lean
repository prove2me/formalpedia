-- Prove2me | Theorems.hex_e2.hex_c3.Thm_BN_IsHermitian_nonsing_inv_real
-- name    : BN.IsHermitian.nonsing_inv_real
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:05:04.013663+00:00
-- url     : https://prove2.me/theorems/e2c30c51-ea01-5335-87a8-6e1f814e97b6
-- title:
--   Is Hermitian: nonsing inv real
-- statement:
--   The Is Hermitian construction uses the nonsing inv real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1682-L1687
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1682-L1687

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
open Finset

theorem BN.IsHermitian.nonsing_inv_real {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (_hU : IsUnit A) :
    A⁻¹.IsHermitian := by sorry
