-- Prove2me | Theorems.hex_66.hex_74.Thm_QIT_posSemidef_trace_mul_le_psdSchattenPNorm_of_tracePower_le_one
-- name    : QIT.posSemidef_trace_mul_le_psdSchattenPNorm_of_tracePower_le_one
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:43:00.088414+00:00
-- url     : https://prove2.me/theorems/667463d1-d165-5492-ba9f-85d3c36729ce
-- title:
--   Noncommutative Holder upper bound for PSD trace pairings, expressed with
-- statement:
--   Noncommutative Holder upper bound for PSD trace pairings, expressed with
--   PSD spectral Schatten expressions.  If the right factor has normalized
--   `q`-power trace, the real trace pairing is bounded by the left factor's
--   Schatten `p` expression.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/States/Schatten.lean#L4361-L4432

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

theorem QIT.posSemidef_trace_mul_le_psdSchattenPNorm_of_tracePower_le_one
    {M B : CMatrix a} (hM : M.PosSemidef) (hB : B.PosSemidef)
    {p q : ℝ} (hpq : p.HolderConjugate q) (hq : 1 ≤ q)
    (hBq : psdTracePower B hB q ≤ 1) :
    ((M * B).trace).re ≤ psdSchattenPNorm M hM ⟨p, hpq.pos⟩ := by sorry
