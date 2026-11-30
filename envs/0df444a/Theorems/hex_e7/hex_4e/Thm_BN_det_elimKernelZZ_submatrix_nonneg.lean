-- Prove2me | Theorems.hex_e7.hex_4e.Thm_BN_det_elimKernelZZ_submatrix_nonneg
-- name    : BN.det_elimKernelZZ_submatrix_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:53:09.474461+00:00
-- url     : https://prove2.me/theorems/e74e9004-f5cb-5af0-a5e5-e8be667692da
-- title:
--   BN: det elim Kernel ZZ submatrix nonneg
-- statement:
--   EL10: a `z`-`z` kernel minor with strictly increasing index maps is
--   nonnegative.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L819-L832
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L819-L832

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
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix

set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
open Finset

theorem BN.det_elimKernelZZ_submatrix_nonneg (t : Fin k → ℝ)
    (ht : ∀ i, 0 < t i) (hmono : Monotone t)
    {n : ℕ} {I J : Fin n → Fin k} (hI : StrictMono I) (hJ : StrictMono J) :
    0 ≤ ((elimKernelZZ t).submatrix I J).det := by sorry
