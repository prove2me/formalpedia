-- Prove2me | Theorems.hex_f7.hex_f0.Thm_BN_det_submatrix_snoc_eq_det_elim
-- name    : BN.det_submatrix_snoc_eq_det_elim
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:40:53.410158+00:00
-- url     : https://prove2.me/theorems/f7f007bf-e914-5814-ae39-5c0b6825593a
-- title:
--   BN: det submatrix snoc eq det elim
-- statement:
--   The BN construction uses the det submatrix snoc eq det elim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L73-L79
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L73-L79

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

theorem BN.det_submatrix_snoc_eq_det_elim (A : Matrix ι ι ℝ) (e : Fin r → ι) (α j : ι) :
    (A.submatrix (Fin.snoc e α) (Fin.snoc e j)).det =
      (A.submatrix (Sum.elim e fun _ : Fin 1 ↦ α)
        (Sum.elim e fun _ : Fin 1 ↦ j)).det := by sorry
