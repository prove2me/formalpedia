-- Prove2me | Theorems.hex_4f.hex_8f.Thm_QIT_cfc_unitary_conj_diagonal_ofReal
-- name    : QIT.cfc_unitary_conj_diagonal_ofReal
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:45:03.295566+00:00
-- url     : https://prove2.me/theorems/4f8f5f1b-2c66-5a72-9a6e-ca697b5f46ab
-- title:
--   Continuous functional calculus, in finite-dimensional matrix form, is
-- statement:
--   Continuous functional calculus, in finite-dimensional matrix form, is
--   entrywise on a real diagonal matrix after a fixed unitary conjugation.  The
--   proof uses polynomial interpolation on the finite spectrum, so it is valid for
--   functions such as negative real powers at zero-spectrum points.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/States/Schatten.lean#L916-L971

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

theorem QIT.cfc_unitary_conj_diagonal_ofReal
    (U : Matrix.unitaryGroup a ℂ) (d : a → ℝ) (f : ℝ → ℝ) :
    cfc f ((U : CMatrix a) * (Matrix.diagonal fun i => (d i : ℂ)) *
        star (U : CMatrix a)) =
      (U : CMatrix a) *
        Matrix.diagonal (fun i => ((f (d i) : ℝ) : ℂ)) *
        star (U : CMatrix a) := by sorry
