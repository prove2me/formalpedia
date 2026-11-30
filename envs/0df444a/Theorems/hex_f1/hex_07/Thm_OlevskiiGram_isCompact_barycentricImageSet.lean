-- Prove2me | Theorems.hex_f1.hex_07.Thm_OlevskiiGram_isCompact_barycentricImageSet
-- name    : OlevskiiGram.isCompact_barycentricImageSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:27:18.633866+00:00
-- url     : https://prove2.me/theorems/f1074afe-78f2-5f28-9c34-7a49b47a8e61
-- title:
--   Olevskii Gram: is Compact barycentric Image Set
-- statement:
--   Barycentric images of compact sets are compact.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1013-L1039
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1013-L1039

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

theorem OlevskiiGram.isCompact_barycentricImageSet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : IsCompact s) (k : ℕ) :
    IsCompact (barycentricImageSet s k) := by sorry
