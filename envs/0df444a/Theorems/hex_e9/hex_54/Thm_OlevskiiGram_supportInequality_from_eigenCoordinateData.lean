-- Prove2me | Theorems.hex_e9.hex_54.Thm_OlevskiiGram_supportInequality_from_eigenCoordinateData
-- name    : OlevskiiGram.supportInequality_from_eigenCoordinateData
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:25:17.489164+00:00
-- url     : https://prove2.me/theorems/e954ea1d-e87c-4650-b7e1-4ee6723bc0f8
-- title:
--   Olevskii Gram: support Inequality from eigen Coordinate Data
-- statement:
--   Positive spectral-coordinate data plus the positive-part support-function
--   property gives the support inequality used in the convex-hull argument.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L1410-L1421
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L1410-L1421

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

theorem OlevskiiGram.supportInequality_from_eigenCoordinateData
    {d : Type*} [Fintype d] [DecidableEq d]
    (A Apos : Matrix d d ℝ)
    (hsupport : HasPositivePartSupportFunction A Apos)
    (hdata : HasPositiveEigenCoordinateData A Apos.trace) :
    ∃ x : d → ℝ,
      InRealUnitCube x ∧
      ∀ G : Matrix d d ℝ,
        RealSymmetric G → RealLoewnerBetweenZeroAndOne G →
          (A * G).trace ≤ realQuadraticForm A x := by sorry
