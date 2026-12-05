-- Prove2me | Theorems.hex_40.hex_20.Thm_QIT_cMatrixPosDefComplexPower_add
-- name    : QIT.cMatrixPosDefComplexPower_add
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:33:48.084579+00:00
-- url     : https://prove2.me/theorems/40205bd0-b066-5598-acc8-26b1f1a024f4
-- title:
--   Positive-definite complex powers multiply by adding exponents
-- statement:
--   Positive-definite complex powers multiply by adding exponents.
--
--   This is the source-aligned algebraic rule needed to factor the Beigi endpoint
--   weighted map into imaginary unitary rotations and the real unital CP endpoint.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/States/Schatten.lean#L1264-L1319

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

theorem QIT.cMatrixPosDefComplexPower_add
    {A : CMatrix a} (hA : A.PosDef) (z w : ℂ) :
    cMatrixPosDefComplexPower A hA z *
        cMatrixPosDefComplexPower A hA w =
      cMatrixPosDefComplexPower A hA (z + w) := by sorry
