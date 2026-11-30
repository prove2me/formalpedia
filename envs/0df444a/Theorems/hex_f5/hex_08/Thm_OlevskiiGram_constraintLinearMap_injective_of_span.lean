-- Prove2me | Theorems.hex_f5.hex_08.Thm_OlevskiiGram_constraintLinearMap_injective_of_span
-- name    : OlevskiiGram.constraintLinearMap_injective_of_span
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:01:06.683647+00:00
-- url     : https://prove2.me/theorems/f50876ed-21f1-5e6a-8138-8fae02b41638
-- title:
--   Olevskii Gram: constraint Linear Map injective of span
-- statement:
--   If the constraint vectors span, then the constraint map is injective.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L183-L206
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L183-L206

import Definitions.hex_a5.hex_c1.Def_Lean_Code_Definitions
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.CStarAlgebra.SpecialFunctions.PosPart
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
set_option autoImplicit true
noncomputable section
open scoped BigOperators MatrixOrder
open OlevskiiGram

theorem OlevskiiGram.constraintLinearMap_injective_of_span
    {n ι : Type*} [Fintype n] [Fintype ι]
    (a : ι → n → ℝ)
    (hspan : Submodule.span ℝ (Set.range a) = ⊤) :
    Function.Injective (constraintLinearMap a) := by sorry
