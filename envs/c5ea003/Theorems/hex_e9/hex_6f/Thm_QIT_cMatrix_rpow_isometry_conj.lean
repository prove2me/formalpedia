-- Prove2me | Theorems.hex_e9.hex_6f.Thm_QIT_cMatrix_rpow_isometry_conj
-- name    : QIT.cMatrix_rpow_isometry_conj
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:35:28.258003+00:00
-- url     : https://prove2.me/theorems/e96f6cdd-fe53-5431-a251-587936f8869a
-- title:
--   Positive real powers commute with rectangular isometry conjugation
-- statement:
--   Positive real powers commute with rectangular isometry conjugation.
--
--   The proof uses the non-unital CFC functoriality for the star homomorphism
--   `X ↦ V X Vᴴ`. The positivity of the exponent is exactly what makes
--   `x ↦ x^s` vanish at zero, so the non-unital calculus applies.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/States/Schatten.lean#L2288-L2334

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








































































namespace QIT.State

variable {b : Type v} [Fintype b] [DecidableEq b]





end QIT.State























open scoped Matrix.Norms.L2Operator

theorem QIT.cMatrix_rpow_isometry_conj
    {r : Type v} [Fintype r] [DecidableEq r]
    (V : Matrix r a ℂ) {A : CMatrix a} (hA : A.PosSemidef)
    (hV : Matrix.conjTranspose V * V = (1 : CMatrix a))
    {s : ℝ} (hs : 0 < s) :
    CFC.rpow (V * A * Matrix.conjTranspose V) s =
      V * CFC.rpow A s * Matrix.conjTranspose V := by sorry
