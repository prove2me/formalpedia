-- Prove2me | Theorems.hex_a1.hex_f6.Thm_QIT_trace_mul_cMatrix_rpow_eq_conjugate_diag_sum
-- name    : QIT.trace_mul_cMatrix_rpow_eq_conjugate_diag_sum
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:48:51.514375+00:00
-- url     : https://prove2.me/theorems/a1f646d4-0148-5ef0-824f-9058d32415d8
-- title:
--   Trace pairing with a PSD right factor power, expanded in that factor's
-- statement:
--   Trace pairing with a PSD right factor power, expanded in that factor's
--   eigenbasis.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/States/Schatten.lean#L2786-L2820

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





















section RpowContinuity

open scoped Matrix.Norms.L2Operator



























end RpowContinuity

theorem QIT.trace_mul_cMatrix_rpow_eq_conjugate_diag_sum
    (M : CMatrix a) {N : CMatrix a} (hN : N.PosSemidef) (s : ℝ) :
    ((M * CFC.rpow N s).trace).re =
      ∑ i,
        ((star (hN.isHermitian.eigenvectorUnitary : CMatrix a) * M *
          (hN.isHermitian.eigenvectorUnitary : CMatrix a)) i i).re *
            hN.isHermitian.eigenvalues i ^ s := by sorry
