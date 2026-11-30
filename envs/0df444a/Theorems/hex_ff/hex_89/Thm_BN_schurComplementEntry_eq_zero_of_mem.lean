-- Prove2me | Theorems.hex_ff.hex_89.Thm_BN_schurComplementEntry_eq_zero_of_mem
-- name    : BN.schurComplementEntry_eq_zero_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:34:15.586032+00:00
-- url     : https://prove2.me/theorems/ff899693-b4ee-55e3-8ea8-e9313344395a
-- title:
--   BN: schur Complement Entry eq zero of mem
-- statement:
--   The BN construction uses the schur Complement Entry eq zero of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1434-L1445
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1434-L1445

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

theorem BN.schurComplementEntry_eq_zero_of_mem {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (e : Fin r → n) (hU : IsUnit (A.submatrix e e))
    (i : Fin r) (j : n) :
    schurComplementEntry A e (e i) j = 0 := by sorry
