-- Prove2me | Theorems.hex_f8.hex_0c.Thm_BN_vecMulVec_div_sqrt
-- name    : BN.vecMulVec_div_sqrt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:15:43.142286+00:00
-- url     : https://prove2.me/theorems/f80cbd54-08f8-5f5d-807b-166164e7d4f6
-- title:
--   BN: vec Mul Vec div sqrt
-- statement:
--   The BN construction uses the vec Mul Vec div sqrt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1976-L1981
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1976-L1981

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

theorem BN.vecMulVec_div_sqrt {n : Type*} (v : n → ℝ) {d : ℝ} (hd : 0 < d) :
    vecMulVec (fun i => v i / Real.sqrt d) (fun i => v i / Real.sqrt d) =
      d⁻¹ • vecMulVec v v := by sorry
