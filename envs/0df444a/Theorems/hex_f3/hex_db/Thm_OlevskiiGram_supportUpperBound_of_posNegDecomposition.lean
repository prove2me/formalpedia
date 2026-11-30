-- Prove2me | Theorems.hex_f3.hex_db.Thm_OlevskiiGram_supportUpperBound_of_posNegDecomposition
-- name    : OlevskiiGram.supportUpperBound_of_posNegDecomposition
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:52:13.088831+00:00
-- url     : https://prove2.me/theorems/f3db80b7-15c1-59f8-bd6c-d66aefdd5ce1
-- title:
--   Olevskii Gram: support Upper Bound of pos Neg Decomposition
-- statement:
--   Upper-bound half of the positive/negative spectral-part support-function
--   argument.  This is enough for the convex-hull separation proof once
--   Ball--Prodromou supplies a cube vector with quadratic value at least
--   `Apos.trace`.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1491-L1511
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1491-L1511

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

theorem OlevskiiGram.supportUpperBound_of_posNegDecomposition
    {n : Type*} [Fintype n] [DecidableEq n]
    (A Apos Aneg : Matrix n n ℝ)
    (hAeq : A = Apos - Aneg)
    (hAposSym : RealSymmetric Apos) (hAnegSym : RealSymmetric Aneg)
    (hAposPSD : RealPSD Apos) (hAnegPSD : RealPSD Aneg) :
    ∀ G : Matrix n n ℝ,
      RealSymmetric G → RealLoewnerBetweenZeroAndOne G →
        (A * G).trace ≤ Apos.trace := by sorry
