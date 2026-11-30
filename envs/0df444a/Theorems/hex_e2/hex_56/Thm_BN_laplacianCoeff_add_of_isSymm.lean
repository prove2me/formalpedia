-- Prove2me | Theorems.hex_e2.hex_56.Thm_BN_laplacianCoeff_add_of_isSymm
-- name    : BN.laplacianCoeff_add_of_isSymm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:06:19.481134+00:00
-- url     : https://prove2.me/theorems/e256671b-697b-59a1-92e2-8bca79966cb6
-- title:
--   BN: laplacian Coeff add of is Symm
-- statement:
--   The BN construction uses the laplacian Coeff add of is Symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L315-L325
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L315-L325

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Mathlib.Data.Fin.Tuple.Sort
import Definitions.hex_98.hex_5d.Def_BN_M_HalfPlane
set_option autoImplicit true
open Matrix Filter
open scoped Matrix Topology
open BN
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
set_option linter.unusedSectionVars false
noncomputable section

theorem BN.laplacianCoeff_add_of_isSymm (X : Matrix n n ℝ) (hX : X.IsSymm) (i j : n) :
    laplacianCoeff X i j + laplacianCoeff X j i =
      if i ≠ j ∧ X i j < 0 then (X i j) ^ 2 else 0 := by sorry
