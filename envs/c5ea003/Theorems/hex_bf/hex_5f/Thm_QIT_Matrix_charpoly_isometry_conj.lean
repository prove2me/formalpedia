-- Prove2me | Theorems.hex_bf.hex_5f.Thm_QIT_Matrix_charpoly_isometry_conj
-- name    : QIT.Matrix.charpoly_isometry_conj
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:29:16.389521+00:00
-- url     : https://prove2.me/theorems/bf5f34e6-b21d-5c99-972d-20f2cb53ca9a
-- title:
--   Rectangular isometry conjugation only adds zero eigenvalues
-- statement:
--   Rectangular isometry conjugation only adds zero eigenvalues.
--
--   This charpoly identity is the finite-dimensional spectral bridge needed when a
--   positive matrix is embedded as `V A Vᴴ` with `Vᴴ V = I`.  Downstream
--   power-trace invariance lemmas can combine it with the Hermitian eigenvalue
--   API; the proof itself is just Mathlib's rectangular `AB`/`BA` characteristic
--   polynomial identity.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/States/Schatten.lean#L442-L468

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























open QIT
open QIT.Matrix

























variable {r : Type v} [Fintype r] [DecidableEq r]

theorem QIT.Matrix.charpoly_isometry_conj
    (V : Matrix r a ℂ) (A : CMatrix a)
    (hV : Matrix.conjTranspose V * V = (1 : CMatrix a)) :
    Polynomial.X ^ Fintype.card a *
        (V * A * Matrix.conjTranspose V).charpoly =
      Polynomial.X ^ Fintype.card r * A.charpoly := by sorry
