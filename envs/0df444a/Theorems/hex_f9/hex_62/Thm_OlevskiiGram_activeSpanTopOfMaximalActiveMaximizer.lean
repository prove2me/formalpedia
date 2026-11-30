-- Prove2me | Theorems.hex_f9.hex_62.Thm_OlevskiiGram_activeSpanTopOfMaximalActiveMaximizer
-- name    : OlevskiiGram.activeSpanTopOfMaximalActiveMaximizer
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:27:10.739075+00:00
-- url     : https://prove2.me/theorems/f9624682-1ce3-5b70-a6bc-f87e10b87e54
-- title:
--   Olevskii Gram: active Span Top Of Maximal Active Maximizer
-- statement:
--   A maximal-active-cardinality maximizer has full active span via the endpoint
--   perturbation argument.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L804-L820
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L804-L820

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

theorem OlevskiiGram.activeSpanTopOfMaximalActiveMaximizer
    {n ι : Type*} [Fintype n] [Fintype ι]
    (a : ι → n → ℝ) (Φ : (n → ℝ) → ℝ)
    (hspan : Submodule.span ℝ (Set.range a) = ⊤)
    (hconv : ConvexOn ℝ (constraintPolytope a) Φ)
    (x₀ : n → ℝ) :
    IsConstraintPolytopeMaximizer a Φ x₀ →
    (∀ x : n → ℝ,
      IsConstraintPolytopeMaximizer a Φ x →
        activeConstraintCount a x ≤ activeConstraintCount a x₀) →
    activeConstraintSpan a x₀ = ⊤ := by sorry
