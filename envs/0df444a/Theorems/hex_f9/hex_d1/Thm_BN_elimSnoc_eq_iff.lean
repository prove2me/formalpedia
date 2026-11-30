-- Prove2me | Theorems.hex_f9.hex_d1.Thm_BN_elimSnoc_eq_iff
-- name    : BN.elimSnoc_eq_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:59:49.242816+00:00
-- url     : https://prove2.me/theorems/f9d12a00-d141-54c3-8520-7ad0caf932dd
-- title:
--   BN: elim Snoc eq iff
-- statement:
--   The BN construction uses the elim Snoc eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L480-L512
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L480-L512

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

theorem BN.elimSnoc_eq_iff {m : ℕ} {e : Fin m → Fin k}
    (he : e.Injective) {zα zj : Fin k} (hzα : zα ∉ Set.range e) (hzj : zj ∉ Set.range e)
    {a b : Fin m.succ} :
    elimSnoc e zα a = elimSnoc e zj b ↔ a = b ∧ (a = Fin.last m → zα = zj) := by sorry
