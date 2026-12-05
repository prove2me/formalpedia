-- Prove2me | Theorems.hex_8f.hex_53.Thm_QIT_cMatrixPosDefComplexPower_mul_rpow_mul_star
-- name    : QIT.cMatrixPosDefComplexPower_mul_rpow_mul_star
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:34:17.616474+00:00
-- url     : https://prove2.me/theorems/8f534b25-abe0-5ed5-904a-f4923a0a34fa
-- title:
--   Complex powers sandwich real powers by adding twice the real part of the
-- statement:
--   Complex powers sandwich real powers by adding twice the real part of the
--   complex exponent:
--   `A^z A^t (A^z)ᴴ = A^(t + 2 Re z)`.
--
--   This finite-dimensional identity is the algebraic spine of the strip
--   interpolation family used for sandwiched Renyi DPI.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/States/Schatten.lean#L1504-L1613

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

theorem QIT.cMatrixPosDefComplexPower_mul_rpow_mul_star
    {A : CMatrix a} (hA : A.PosDef) (z : ℂ) (t : ℝ) :
    cMatrixPosDefComplexPower A hA z * CFC.rpow A t *
        star (cMatrixPosDefComplexPower A hA z) =
      CFC.rpow A (t + 2 * z.re) := by sorry
