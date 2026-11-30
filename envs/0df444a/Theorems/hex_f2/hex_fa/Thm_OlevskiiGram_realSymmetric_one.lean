-- Prove2me | Theorems.hex_f2.hex_fa.Thm_OlevskiiGram_realSymmetric_one
-- name    : OlevskiiGram.realSymmetric_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:52:28.344811+00:00
-- url     : https://prove2.me/theorems/f2fa6a63-b81c-4e12-89e3-c94b5c86d704
-- title:
--   Olevskii Gram: real Symmetric one
-- statement:
--   The identity matrix is real symmetric.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1360-L1368
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1360-L1368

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

theorem OlevskiiGram.realSymmetric_one
    {n : Type*} [DecidableEq n] :
    RealSymmetric (1 : Matrix n n ℝ) := by sorry
