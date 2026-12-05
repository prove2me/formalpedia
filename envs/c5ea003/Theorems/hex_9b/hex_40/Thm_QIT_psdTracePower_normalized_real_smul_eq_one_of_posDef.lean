-- Prove2me | Theorems.hex_9b.hex_40.Thm_QIT_psdTracePower_normalized_real_smul_eq_one_of_posDef
-- name    : QIT.psdTracePower_normalized_real_smul_eq_one_of_posDef
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:48:38.319112+00:00
-- url     : https://prove2.me/theorems/9b403d70-2b49-5702-abef-949cb9e4db8d
-- title:
--   Scaling a positive-definite matrix by the inverse `q`-power trace factor
-- statement:
--   Scaling a positive-definite matrix by the inverse `q`-power trace factor
--   normalizes its `q`-power trace to one.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/States/Schatten.lean#L3712-L3746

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

theorem QIT.psdTracePower_normalized_real_smul_eq_one_of_posDef [Nonempty a]
    {C : CMatrix a} (hC : C.PosDef) {q : ℝ} (hq : 0 < q) :
    psdTracePower
        (((psdTracePower C hC.posSemidef q) ^ (-(1 / q))) • C : CMatrix a)
        (Matrix.PosSemidef.smul hC.posSemidef
          (Real.rpow_nonneg (psdTracePower_nonneg C hC.posSemidef q) (-(1 / q))))
        q = 1 := by sorry
