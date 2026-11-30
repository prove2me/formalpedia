-- Prove2me | Theorems.hex_f6.hex_0a.Thm_OlevskiiGram_trace_transpose_mul_eq_trace_realSymmPart_mul_of_realSymmetric
-- name    : OlevskiiGram.trace_transpose_mul_eq_trace_realSymmPart_mul_of_realSymmetric
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:36:06.580189+00:00
-- url     : https://prove2.me/theorems/f60a4790-135a-5527-b492-73b44ec06fcb
-- title:
--   Olevskii Gram: trace transpose mul eq trace real Symm Part mul of real Symmetric
-- statement:
--   A symmetric right factor only sees the symmetric part of the left factor.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1177-L1183
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1177-L1183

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

theorem OlevskiiGram.trace_transpose_mul_eq_trace_realSymmPart_mul_of_realSymmetric
    {d : Type*} [Fintype d]
    (A T : Matrix d d ℝ) (hT : RealSymmetric T) :
    (A.transpose * T).trace = (realSymmPart A * T).trace := by sorry
