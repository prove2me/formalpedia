-- Prove2me | Theorems.hex_e3.hex_e3.Thm_OlevskiiGram_matrixInner_eq_trace_transpose_mul
-- name    : OlevskiiGram.matrixInner_eq_trace_transpose_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:03:20.510134+00:00
-- url     : https://prove2.me/theorems/e3e3c728-f632-5913-aac4-02153b251a9a
-- title:
--   Olevskii Gram: matrix Inner eq trace transpose mul
-- statement:
--   For the matrix inner product induced by the identity positive matrix, the
--   Frobenius pairing is the trace pairing against the transpose.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L899-L908
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L899-L908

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

theorem OlevskiiGram.matrixInner_eq_trace_transpose_mul
    {n : Type*} [Fintype n] [DecidableEq n]
    (A G : Matrix n n ℝ) :
    letI := Matrix.toMatrixInnerProductSpace
      (1 : Matrix n n ℝ) Matrix.PosSemidef.one
    inner ℝ A G = (A.transpose * G).trace := by sorry
