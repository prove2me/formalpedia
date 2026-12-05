-- Prove2me | Theorems.hex_9b.hex_88.Thm_QIT_cMatrix_rpow_trace_re_tendsto_add_pos_smul_one
-- name    : QIT.cMatrix_rpow_trace_re_tendsto_add_pos_smul_one
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:39:45.048568+00:00
-- url     : https://prove2.me/theorems/9b88ce5d-fb70-5e12-8d91-42f23918ee1e
-- title:
--   Right-regularizing a PSD matrix by `ε I` preserves the positive-power trace
-- statement:
--   Right-regularizing a PSD matrix by `ε I` preserves the positive-power trace
--   in the limit `ε → 0+`.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/States/Schatten.lean#L2437-L2455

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

theorem QIT.cMatrix_rpow_trace_re_tendsto_add_pos_smul_one
    {A : CMatrix a} (hA : A.PosSemidef) {p : ℝ} (hp : 0 < p) :
    Filter.Tendsto
      (fun ε : ℝ => ((CFC.rpow (A + ε • (1 : CMatrix a)) p).trace).re)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds ((CFC.rpow A p).trace.re)) := by sorry
