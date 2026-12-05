-- Prove2me | Theorems.hex_8c.hex_6b.Thm_QIT_psdTracePower_le_posSemidef_sum_diagonal_re_rpow
-- name    : QIT.psdTracePower_le_posSemidef_sum_diagonal_re_rpow
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:42:45.798872+00:00
-- url     : https://prove2.me/theorems/8c6bb116-753e-51af-8c87-a7e0c3f10291
-- title:
--   PSD power traces are bounded by the sum of diagonal `p`-powers in the
-- statement:
--   PSD power traces are bounded by the sum of diagonal `p`-powers in the
--   concave range `0 ≤ p ≤ 1`.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/States/Schatten.lean#L2750-L2784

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

theorem QIT.psdTracePower_le_posSemidef_sum_diagonal_re_rpow
    {B : CMatrix a} (hB : B.PosSemidef) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    psdTracePower B hB p ≤ ∑ i, (B i i).re ^ p := by sorry
