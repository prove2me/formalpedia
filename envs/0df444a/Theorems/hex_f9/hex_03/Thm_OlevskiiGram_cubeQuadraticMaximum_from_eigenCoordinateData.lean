-- Prove2me | Theorems.hex_f9.hex_03.Thm_OlevskiiGram_cubeQuadraticMaximum_from_eigenCoordinateData
-- name    : OlevskiiGram.cubeQuadraticMaximum_from_eigenCoordinateData
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:37:58.482246+00:00
-- url     : https://prove2.me/theorems/f9031b13-aa7d-5ebe-ae7f-aba7ddb4641a
-- title:
--   Olevskii Gram: cube Quadratic Maximum from eigen Coordinate Data
-- statement:
--   Eigen-coordinate data feeds directly into the BP cube quadratic maximum.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L1376-L1381
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L1376-L1381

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

theorem OlevskiiGram.cubeQuadraticMaximum_from_eigenCoordinateData
    {d : Type*} [Fintype d] (A : Matrix d d ℝ) (τ : ℝ)
    (hdata : HasPositiveEigenCoordinateData A τ) :
    ∃ x : d → ℝ, InRealUnitCube x ∧ τ ≤ realQuadraticForm A x := by sorry
