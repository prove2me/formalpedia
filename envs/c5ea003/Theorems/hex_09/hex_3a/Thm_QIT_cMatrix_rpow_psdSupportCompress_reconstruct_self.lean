-- Prove2me | Theorems.hex_09.hex_3a.Thm_QIT_cMatrix_rpow_psdSupportCompress_reconstruct_self
-- name    : QIT.cMatrix_rpow_psdSupportCompress_reconstruct_self
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:38:25.201518+00:00
-- url     : https://prove2.me/theorems/093af851-4f01-4472-a02c-af41bdf79c47
-- title:
--   Any nonzero real power of a PSD reference is recovered by compressing the
-- statement:
--   Any nonzero real power of a PSD reference is recovered by compressing the
--   reference to its positive spectral support, taking the power there, and
--   embedding back.  This is the support-domain power identity needed for the
--   high-`α` finite branch, where the reference exponent is negative.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/States/Schatten.lean#L3546-L3613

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

theorem QIT.cMatrix_rpow_psdSupportCompress_reconstruct_self
    (N : CMatrix a) (hN : N.PosSemidef) {s : ℝ} (hs : s ≠ 0) :
    let V : Matrix a (psdSupportIndex N hN) ℂ := psdSupportIsometry N hN
    V * CFC.rpow (psdSupportCompress N hN N) s * Matrix.conjTranspose V =
      CFC.rpow N s := by sorry
