-- Prove2me | Theorems.hex_fe.hex_fc.Thm_OlevskiiGram_inactiveConstraint_has_room
-- name    : OlevskiiGram.inactiveConstraint_has_room
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:02:20.48528+00:00
-- url     : https://prove2.me/theorems/fefc83fb-ddcd-5040-a0b4-d7e00e913284
-- title:
--   Olevskii Gram: inactive Constraint has room
-- statement:
--   A single inactive constraint has a positive interval of allowed motion.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L271-L287
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L271-L287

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

theorem OlevskiiGram.inactiveConstraint_has_room
    {n ι : Type*} [Fintype n]
    (a : ι → n → ℝ) (x h : n → ℝ) {j : ι}
    (hj : |realDot x (a j)| < 1) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, |t| ≤ δ → |realDot (x + t • h) (a j)| ≤ 1 := by sorry
