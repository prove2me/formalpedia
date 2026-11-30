-- Prove2me | Theorems.hex_dc.hex_35.Thm_OlevskiiGram_realPSD_posSemidef
-- name    : OlevskiiGram.realPSD_posSemidef
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:46:24.257585+00:00
-- url     : https://prove2.me/theorems/dc351603-26f5-547f-9c9b-a1d1eb5d02f5
-- title:
--   Olevskii Gram: real PSD pos Semidef
-- statement:
--   Bridge from the scaffold's real PSD predicate to Mathlib's matrix PSD predicate.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1276-L1285
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1276-L1285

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

theorem OlevskiiGram.realPSD_posSemidef
    {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) :
    RealSymmetric A → RealPSD A → A.PosSemidef := by sorry
