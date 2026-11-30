-- Prove2me | Theorems.hex_e7.hex_bb.Thm_OlevskiiGram_realSymmetric_realRankOne
-- name    : OlevskiiGram.realSymmetric_realRankOne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:10:48.331644+00:00
-- url     : https://prove2.me/theorems/e7bbb017-1b3b-4da9-a6a1-5a92be8dc8e4
-- title:
--   Olevskii Gram: real Symmetric real Rank One
-- statement:
--   Rank-one real matrices are symmetric.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1147-L1151
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1147-L1151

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

theorem OlevskiiGram.realSymmetric_realRankOne
    {d : Type*} (q : d → ℝ) :
    RealSymmetric (realRankOne q) := by sorry
