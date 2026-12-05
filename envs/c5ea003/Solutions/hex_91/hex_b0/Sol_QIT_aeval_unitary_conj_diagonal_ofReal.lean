-- Prove2me | solution 1 for QIT.aeval_unitary_conj_diagonal_ofReal
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:33:56.602694+00:00
-- url     : https://prove2.me/submissions/f6ac44d2-30eb-4d01-8981-75abb928f850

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
import Theorems.hex_97.hex_64.Thm_QIT_aeval_diagonal_ofReal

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
    (U : Matrix.unitaryGroup a ℂ) (d : a → ℝ) (p : Polynomial ℝ) :
    aeval ((U : CMatrix a) * (Matrix.diagonal fun i => (d i : ℂ)) *
        star (U : CMatrix a)) p =
      (U : CMatrix a) *
        Matrix.diagonal (fun i => ((p.eval (d i) : ℝ) : ℂ)) *
        star (U : CMatrix a) := by
  let D : CMatrix a := Matrix.diagonal fun i => (d i : ℂ)
  have hmap :
      (Unitary.conjStarAlgAut ℂ (CMatrix a) U)
        (aeval D p) =
        aeval ((Unitary.conjStarAlgAut ℂ (CMatrix a) U) D) p := by
    simpa using
      (Polynomial.aeval_algHom_apply
        ((Unitary.conjStarAlgAut ℂ (CMatrix a) U).restrictScalars ℝ)
          D p).symm
  have hdiag := aeval_diagonal_ofReal d p
  calc
    aeval ((U : CMatrix a) * (Matrix.diagonal fun i => (d i : ℂ)) *
        star (U : CMatrix a)) p =
        aeval ((Unitary.conjStarAlgAut ℂ (CMatrix a) U) D) p := by
          simp [D, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc]
    _ = (Unitary.conjStarAlgAut ℂ (CMatrix a) U) (aeval D p) := hmap.symm
    _ = (Unitary.conjStarAlgAut ℂ (CMatrix a) U)
          (Matrix.diagonal (fun i => ((p.eval (d i) : ℝ) : ℂ))) := by
          rw [hdiag]
    _ = (U : CMatrix a) *
        Matrix.diagonal (fun i => ((p.eval (d i) : ℝ) : ℂ)) *
        star (U : CMatrix a) := by
          simp [Unitary.conjStarAlgAut_apply]
