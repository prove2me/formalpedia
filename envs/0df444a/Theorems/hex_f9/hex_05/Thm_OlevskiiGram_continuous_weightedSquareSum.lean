-- Prove2me | Theorems.hex_f9.hex_05.Thm_OlevskiiGram_continuous_weightedSquareSum
-- name    : OlevskiiGram.continuous_weightedSquareSum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:58:45.356237+00:00
-- url     : https://prove2.me/theorems/f9058007-b624-5ee7-8e13-f1b6d5d32ff2
-- title:
--   Olevskii Gram: continuous weighted Square Sum
-- statement:
--   The finite weighted diagonal quadratic form is continuous.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L182-L186
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L182-L186

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram

theorem OlevskiiGram.continuous_weightedSquareSum
    {n : Type*} [Fintype n] (c : n → ℝ) :
    Continuous (weightedSquareSum c) := by sorry
