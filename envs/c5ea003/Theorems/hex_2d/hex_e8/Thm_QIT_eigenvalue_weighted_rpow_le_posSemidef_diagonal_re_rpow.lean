-- Prove2me | Theorems.hex_2d.hex_e8.Thm_QIT_eigenvalue_weighted_rpow_le_posSemidef_diagonal_re_rpow
-- name    : QIT.eigenvalue_weighted_rpow_le_posSemidef_diagonal_re_rpow
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:39:04.334333+00:00
-- url     : https://prove2.me/theorems/2de88c50-daec-5957-901b-96429ee43f2a
-- title:
--   Concave Jensen bound for PSD diagonal entries in the range `0 ≤ p ≤ 1`:
-- statement:
--   Concave Jensen bound for PSD diagonal entries in the range `0 ≤ p ≤ 1`:
--   the spectral `p`-power average of a diagonal entry is bounded by the
--   `p`-power of that diagonal entry.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/States/Schatten.lean#L727-L757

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

theorem QIT.eigenvalue_weighted_rpow_le_posSemidef_diagonal_re_rpow
    {B : CMatrix a} (hB : B.PosSemidef) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i : a) :
    (∑ j, Complex.normSq ((hB.isHermitian.eigenvectorUnitary : CMatrix a) i j) *
        hB.isHermitian.eigenvalues j ^ p) ≤
      (B i i).re ^ p := by sorry
