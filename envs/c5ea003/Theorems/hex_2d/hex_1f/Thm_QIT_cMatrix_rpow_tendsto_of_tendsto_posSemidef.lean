-- Prove2me | Theorems.hex_2d.hex_1f.Thm_QIT_cMatrix_rpow_tendsto_of_tendsto_posSemidef
-- name    : QIT.cMatrix_rpow_tendsto_of_tendsto_posSemidef
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:38:41.790299+00:00
-- url     : https://prove2.me/theorems/2d1fa12a-3e86-5300-a35b-60ad8665b74e
-- title:
--   Real positive matrix powers are continuous along PSD-constrained
-- statement:
--   Real positive matrix powers are continuous along PSD-constrained
--   convergent filters.  This is the finite-dimensional CFC continuity step needed
--   to pass from positive-definite regularizations back to PSD witnesses.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/States/Schatten.lean#L2336-L2374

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

theorem QIT.cMatrix_rpow_tendsto_of_tendsto_posSemidef
    {X : Type*} {l : Filter X} {F : X → CMatrix a} {A : CMatrix a}
    {p : ℝ} (hp : 0 < p)
    (hF : Filter.Tendsto F l (nhds A))
    (hFpsd : ∀ᶠ x in l, (F x).PosSemidef)
    (hA : A.PosSemidef) :
    Filter.Tendsto (fun x => CFC.rpow (F x) p) l
      (nhds (CFC.rpow A p)) := by sorry
