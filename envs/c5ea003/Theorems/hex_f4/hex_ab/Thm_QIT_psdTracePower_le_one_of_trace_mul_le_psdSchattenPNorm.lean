-- Prove2me | Theorems.hex_f4.hex_ab.Thm_QIT_psdTracePower_le_one_of_trace_mul_le_psdSchattenPNorm
-- name    : QIT.psdTracePower_le_one_of_trace_mul_le_psdSchattenPNorm
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:50:43.127085+00:00
-- url     : https://prove2.me/theorems/f4ab574f-cee8-5529-bac1-8820b79b26f2
-- title:
--   Dual `q`-unit-ball criterion for PSD Schatten expressions
-- statement:
--   Dual `q`-unit-ball criterion for PSD Schatten expressions.
--
--   If a positive matrix pairs against every PSD test matrix no larger than that
--   test matrix's `p`-Schatten expression, then its `q`-power trace is at most one.
--   The proof tests the bound on `B^(q-1)`, so this is the reverse direction needed
--   to turn trace-pairing estimates into the rotated-adjoint `q`-ball contraction
--   in the sandwiched Renyi DPI route.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/States/Schatten.lean#L4506-L4604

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

theorem QIT.psdTracePower_le_one_of_trace_mul_le_psdSchattenPNorm
    {B : CMatrix a} (hB : B.PosSemidef) {p q : ℝ}
    (hpq : p.HolderConjugate q)
    (hbound : ∀ M : CMatrix a, ∀ hM : M.PosSemidef,
      ((M * B).trace).re ≤ psdSchattenPNorm M hM ⟨p, hpq.pos⟩) :
    psdTracePower B hB q ≤ 1 := by sorry
