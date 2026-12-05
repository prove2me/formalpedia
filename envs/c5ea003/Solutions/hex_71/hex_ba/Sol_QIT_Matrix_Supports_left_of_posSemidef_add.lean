-- Prove2me | solution 1 for QIT.Matrix.Supports.left_of_posSemidef_add
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:29:18.626348+00:00
-- url     : https://prove2.me/submissions/8f5f57f6-3e1e-468f-870c-0ff357f81371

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























open QIT
open QIT.Matrix

omit [DecidableEq a] in

theorem solution {M N : CMatrix a}
    (hM : M.PosSemidef) (hN : N.PosSemidef) :
    Supports M (M + N) := by
  intro v hv
  let qM : ℂ := dotProduct (star v) (Matrix.mulVec M v)
  let qN : ℂ := dotProduct (star v) (Matrix.mulVec N v)
  let f : Bool → ℂ := fun b => cond b qM qN
  have hsum_zero : ∑ b : Bool, f b = 0 := by
    have h := congrArg (fun w => dotProduct (star v) w) hv
    simp [f, qM, qN, Matrix.add_mulVec, dotProduct_add] at h ⊢
    exact h
  have hnonneg : ∀ b ∈ (Finset.univ : Finset Bool), 0 ≤ f b := by
    intro b _hb
    cases b <;> simp [f, qM, qN, hM.dotProduct_mulVec_nonneg,
      hN.dotProduct_mulVec_nonneg]
  have hqM_zero : qM = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero true
      (Finset.mem_univ true)
  exact (hM.dotProduct_mulVec_zero_iff v).mp hqM_zero
