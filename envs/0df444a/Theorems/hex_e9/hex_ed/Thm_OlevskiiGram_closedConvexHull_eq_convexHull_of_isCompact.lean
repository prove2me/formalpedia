-- Prove2me | Theorems.hex_e9.hex_ed.Thm_OlevskiiGram_closedConvexHull_eq_convexHull_of_isCompact
-- name    : OlevskiiGram.closedConvexHull_eq_convexHull_of_isCompact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:35:09.285667+00:00
-- url     : https://prove2.me/theorems/e9edb4af-8321-4d43-80bc-be8f00504ad9
-- title:
--   Olevskii Gram: closed Convex Hull eq convex Hull of is Compact
-- statement:
--   For compact sets in finite dimension, closed convex hull equals convex hull.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1118-L1123
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1118-L1123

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

theorem OlevskiiGram.closedConvexHull_eq_convexHull_of_isCompact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : IsCompact s) :
    closedConvexHull ℝ s = convexHull ℝ s := by sorry
