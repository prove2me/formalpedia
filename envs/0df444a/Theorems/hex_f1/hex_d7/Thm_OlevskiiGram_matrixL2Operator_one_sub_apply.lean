-- Prove2me | Theorems.hex_f1.hex_d7.Thm_OlevskiiGram_matrixL2Operator_one_sub_apply
-- name    : OlevskiiGram.matrixL2Operator_one_sub_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:31:52.637511+00:00
-- url     : https://prove2.me/theorems/f1d7c050-586b-5d7e-8bf9-bd57b2ea5eb4
-- title:
--   Olevskii Gram: matrix L2 Operator one sub apply
-- statement:
--   The Olevskii Gram construction uses the matrix L2 Operator one sub apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ComplexReduction.lean#L75-L79
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ComplexReduction.lean#L75-L79

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Definitions.hex_df.hex_83.Def_Lean_Code_ComplexReduction
set_option autoImplicit true
noncomputable section
open scoped BigOperators ComplexConjugate ComplexOrder
open OlevskiiGram

theorem OlevskiiGram.matrixL2Operator_one_sub_apply
    {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (x : Fin N → ℂ) :
    matrixL2Operator (1 - A) (WithLp.toLp 2 x) =
      WithLp.toLp 2 x - matrixL2Operator A (WithLp.toLp 2 x) := by sorry
