-- Prove2me | Theorems.hex_c4.hex_13.Thm_QIT_Matrix_roots_re_rpow_sum_eq_of_X_pow_mul_eq
-- name    : QIT.Matrix.roots_re_rpow_sum_eq_of_X_pow_mul_eq
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:30:03.418291+00:00
-- url     : https://prove2.me/theorems/c413fb20-76a0-56ac-ab75-d4b9173648f4
-- title:
--   If two characteristic-polynomial identities differ only by powers of `X`,
-- statement:
--   If two characteristic-polynomial identities differ only by powers of `X`,
--   then the positive real-power sums over their nonzero roots agree.
--
--   This is the root-level handoff for rectangular isometry embeddings: the
--   extra roots produced by `V A Vᴴ` are zeros, and positive powers kill them.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/States/Schatten.lean#L481-L503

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

theorem QIT.Matrix.roots_re_rpow_sum_eq_of_X_pow_mul_eq
    {P Q : ℂ[X]} {m n : ℕ} {p : ℝ} (hp : 0 < p)
    (hP : P ≠ 0) (hQ : Q ≠ 0)
    (h : Polynomial.X ^ m * P = Polynomial.X ^ n * Q) :
    (P.roots.map (fun z : ℂ => z.re ^ p)).sum =
      (Q.roots.map (fun z : ℂ => z.re ^ p)).sum := by sorry
