-- Prove2me | Theorems.hex_be.hex_bf.Thm_QIT_psdTraceReverseHolderOptimizer_props
-- name    : QIT.psdTraceReverseHolderOptimizer_props
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:50:59.021299+00:00
-- url     : https://prove2.me/theorems/bebf0689-c083-56db-8d9e-28049359fb0d
-- title:
--   The explicit reverse-Holder optimizer is a normalized supporting PSD
-- statement:
--   The explicit reverse-Holder optimizer is a normalized supporting PSD
--   side-state and attains the Schatten expression whenever `Tr M^p` is strictly
--   positive.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/States/Schatten.lean#L4846-L4954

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

theorem QIT.psdTraceReverseHolderOptimizer_props
    {M : CMatrix a} (hM : M.PosSemidef)
    {p : ℝ} (hp0 : 0 < p)
    (hSpos : 0 < psdTracePower M hM p) :
    ∃ _hN : (psdTraceReverseHolderOptimizer M hM p).PosSemidef,
      (psdTraceReverseHolderOptimizer M hM p).trace.re = 1 ∧
        Matrix.Supports M (psdTraceReverseHolderOptimizer M hM p) ∧
          psdSchattenPNorm M hM ⟨p, hp0⟩ =
            ((M * CFC.rpow (psdTraceReverseHolderOptimizer M hM p)
                (1 - 1 / p)).trace).re := by sorry
