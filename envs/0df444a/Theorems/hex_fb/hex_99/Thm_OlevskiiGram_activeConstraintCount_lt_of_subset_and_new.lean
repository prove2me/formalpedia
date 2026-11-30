-- Prove2me | Theorems.hex_fb.hex_99.Thm_OlevskiiGram_activeConstraintCount_lt_of_subset_and_new
-- name    : OlevskiiGram.activeConstraintCount_lt_of_subset_and_new
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:54:03.400909+00:00
-- url     : https://prove2.me/theorems/fb997ae1-16e4-59ec-8d6e-63cbaeeab116
-- title:
--   Olevskii Gram: active Constraint Count lt of subset and new
-- statement:
--   Adding one genuinely new active index strictly increases the active count.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L53-L68
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L53-L68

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

theorem OlevskiiGram.activeConstraintCount_lt_of_subset_and_new
    {n ι : Type*} [Fintype n] [Fintype ι]
    (a : ι → n → ℝ) (x y : n → ℝ)
    (hsubset : activeConstraintIndexSet a x ⊆ activeConstraintIndexSet a y)
    {jNew : ι}
    (hjOld : jNew ∉ activeConstraintIndexSet a x)
    (hjNew : jNew ∈ activeConstraintIndexSet a y) :
    activeConstraintCount a x < activeConstraintCount a y := by sorry
