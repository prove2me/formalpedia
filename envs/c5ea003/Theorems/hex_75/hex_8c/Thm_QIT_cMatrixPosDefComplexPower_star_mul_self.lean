-- Prove2me | Theorems.hex_75.hex_8c.Thm_QIT_cMatrixPosDefComplexPower_star_mul_self
-- name    : QIT.cMatrixPosDefComplexPower_star_mul_self
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:34:24.025555+00:00
-- url     : https://prove2.me/theorems/758cb6d4-7f9e-5565-9c7a-3aaa13a009bb
-- title:
--   Complex powers satisfy the boundary identity
-- statement:
--   Complex powers satisfy the boundary identity
--   `(A^z)ᴴ A^z = A^(2 Re z)` for positive-definite matrices.
--
--   This is the finite-dimensional matrix-power endpoint used by the
--   Riesz-Thorin interpolation route.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/States/Schatten.lean#L1321-L1409

import Definitions.hex_c9.hex_3d.Def_QIT_States_Schatten
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Instances.Matrix
import Mathlib.Data.Fintype.Basic

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/














/-!
# Finite-dimensional Schatten `p`-norm kernels

This module introduces the PSD matrix power-trace expression, the associated
spectral Schatten `p`-norm expression, and the finite-dimensional PSD trace
Holder upper bounds used by the one-shot Renyi proof route.

The reverse-Holder and support-domination side of the route is handled by
separate negative-power infrastructure.
-/



open scoped ComplexOrder MatrixOrder NNReal

open Matrix Polynomial

open QIT

universe u v



variable {a : Type u} [Fintype a] [DecidableEq a]























namespace QIT.Matrix

























variable {r : Type v} [Fintype r] [DecidableEq r]











end QIT.Matrix

theorem QIT.cMatrixPosDefComplexPower_star_mul_self
    {A : CMatrix a} (hA : A.PosDef) (z : ℂ) :
    star (cMatrixPosDefComplexPower A hA z) *
        cMatrixPosDefComplexPower A hA z =
      CFC.rpow A (2 * z.re) := by sorry
