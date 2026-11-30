-- Prove2me | Theorems.hex_dc.hex_79.Thm_OlevskiiGram_realQuadraticForm_realSymmPart
-- name    : OlevskiiGram.realQuadraticForm_realSymmPart
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:43:10.872687+00:00
-- url     : https://prove2.me/theorems/dc79800b-deda-5889-a331-db5d2afe352a
-- title:
--   Olevskii Gram: real Quadratic Form real Symm Part
-- statement:
--   Quadratic forms only see the symmetric part of a real matrix.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1209-L1215
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1209-L1215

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

theorem OlevskiiGram.realQuadraticForm_realSymmPart
    {d : Type*} [Fintype d]
    (A : Matrix d d ℝ) (q : d → ℝ) :
    realQuadraticForm (realSymmPart A) q = realQuadraticForm A q := by sorry
