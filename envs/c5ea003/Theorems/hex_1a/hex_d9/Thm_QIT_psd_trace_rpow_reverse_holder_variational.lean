-- Prove2me | Theorems.hex_1a.hex_d9.Thm_QIT_psd_trace_rpow_reverse_holder_variational
-- name    : QIT.psd_trace_rpow_reverse_holder_variational
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:49:42.599009+00:00
-- url     : https://prove2.me/theorems/1ad9072e-58d2-52d5-a0d4-7b2f901eaaef
-- title:
--   Source-shaped PSD trace reverse-Holder lower bound for the
-- statement:
--   Source-shaped PSD trace reverse-Holder lower bound for the
--   `0 < p < 1` side of Tomamichel's Schatten variational formula.  The
--   support hypothesis is the finite-dimensional kernel-inclusion form of
--   `M << N`, and `r = 1 - 1 / p` is negative in this range.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/States/Schatten.lean#L4657-L4718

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








































































































namespace QIT.SchattenOrder



















end QIT.SchattenOrder

theorem QIT.psd_trace_rpow_reverse_holder_variational
    {M N : CMatrix a} (hM : M.PosSemidef) (hN : N.PosSemidef)
    (hNtr : N.trace.re = 1)
    (hSupport : Matrix.Supports M N)
    {p r : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hr : r = 1 - 1 / p) :
    psdSchattenPNorm M hM ⟨p, hp0⟩ ≤ ((M * CFC.rpow N r).trace).re := by sorry
