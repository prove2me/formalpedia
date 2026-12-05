-- Prove2me | solution 1 for QIT.trace_mul_unitary_conj_diagonal_ofReal_re
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:49:51.801228+00:00
-- url     : https://prove2.me/submissions/ac8918a5-f38e-4ba2-92c2-a06210109f12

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
import Theorems.hex_5a.hex_d0.Thm_QIT_trace_unitary_conj_diagonal_ofReal_re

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

theorem solution
    (U : Matrix.unitaryGroup a ℂ) (d e : a → ℝ) :
    ((((U : CMatrix a) * (Matrix.diagonal fun i => (d i : ℂ)) *
        star (U : CMatrix a)) *
      ((U : CMatrix a) * (Matrix.diagonal fun i => (e i : ℂ)) *
        star (U : CMatrix a))).trace).re = ∑ i, d i * e i := by
  let D : CMatrix a := Matrix.diagonal fun i => (d i : ℂ)
  let E : CMatrix a := Matrix.diagonal fun i => (e i : ℂ)
  have hUU : star (U : CMatrix a) * (U : CMatrix a) = 1 :=
    Unitary.coe_star_mul_self U
  have hprod :
      ((U : CMatrix a) * D * star (U : CMatrix a)) *
        ((U : CMatrix a) * E * star (U : CMatrix a)) =
          (U : CMatrix a) * (D * E) * star (U : CMatrix a) := by
    calc
      ((U : CMatrix a) * D * star (U : CMatrix a)) *
        ((U : CMatrix a) * E * star (U : CMatrix a))
          = (U : CMatrix a) * D * (star (U : CMatrix a) * (U : CMatrix a)) *
              E * star (U : CMatrix a) := by noncomm_ring
      _ = (U : CMatrix a) * (D * E) * star (U : CMatrix a) := by
              rw [hUU]
              noncomm_ring
  calc
    ((((U : CMatrix a) * (Matrix.diagonal fun i => (d i : ℂ)) *
        star (U : CMatrix a)) *
      ((U : CMatrix a) * (Matrix.diagonal fun i => (e i : ℂ)) *
        star (U : CMatrix a))).trace).re
        = (((U : CMatrix a) * (D * E) * star (U : CMatrix a)).trace).re := by
            rw [hprod]
    _ = ∑ i, d i * e i := by
            have hDE :
                D * E = Matrix.diagonal (fun i => (((d i * e i : ℝ)) : ℂ)) := by
              dsimp [D, E]
              rw [Matrix.diagonal_mul_diagonal]
              ext i j
              simp [Complex.ofReal_mul]
            rw [hDE]
            simpa using trace_unitary_conj_diagonal_ofReal_re U (fun i => d i * e i)
