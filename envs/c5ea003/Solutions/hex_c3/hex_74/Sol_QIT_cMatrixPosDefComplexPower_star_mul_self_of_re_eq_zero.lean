-- Prove2me | solution 1 for QIT.cMatrixPosDefComplexPower_star_mul_self_of_re_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:34:41.683745+00:00
-- url     : https://prove2.me/submissions/0682b308-89f3-4008-988b-fa09fdc70f65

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

theorem solution
    {A : CMatrix a} (hA : A.PosDef) {z : ℂ} (hz : z.re = 0) :
    star (cMatrixPosDefComplexPower A hA z) *
        cMatrixPosDefComplexPower A hA z = 1 := by
  let U : Matrix.unitaryGroup a ℂ := hA.posSemidef.isHermitian.eigenvectorUnitary
  let d : a → ℝ := hA.posSemidef.isHermitian.eigenvalues
  let D : CMatrix a :=
    Matrix.diagonal
      (fun i => Complex.exp (z * ((Real.log (d i) : ℝ) : ℂ)))
  have hDunit : star D * D = (1 : CMatrix a) := by
    ext i j
    by_cases hij : i = j
    · subst j
      have harg_re : (z * ((Real.log (d i) : ℝ) : ℂ)).re = 0 := by
        simp [Complex.mul_re, hz]
      have hnorm : ‖Complex.exp (z * ((Real.log (d i) : ℝ) : ℂ))‖ = 1 := by
        rw [Complex.norm_exp, harg_re, Real.exp_zero]
      have hnormSq :
          Complex.normSq (Complex.exp (z * ((Real.log (d i) : ℝ) : ℂ))) = 1 := by
        rw [Complex.normSq_eq_norm_sq, hnorm]
        norm_num
      have hstar_mul :
          (starRingEnd ℂ) (Complex.exp (z * ((Real.log (d i) : ℝ) : ℂ))) *
              Complex.exp (z * ((Real.log (d i) : ℝ) : ℂ)) = 1 := by
        rw [← Complex.normSq_eq_conj_mul_self]
        exact_mod_cast hnormSq
      simpa [D, Matrix.mul_apply, Matrix.diagonal, Matrix.conjTranspose_apply] using hstar_mul
    · have hji : ¬ j = i := fun h => hij h.symm
      simp [D, Matrix.mul_apply, Matrix.diagonal, hij, hji]
  have hUct : Matrix.conjTranspose (U : CMatrix a) = star (U : CMatrix a) := by
    rw [← Matrix.star_eq_conjTranspose]
  have hstarUct : Matrix.conjTranspose (star (U : CMatrix a)) = (U : CMatrix a) := by
    rw [← Matrix.star_eq_conjTranspose, star_star]
  have hDct : Matrix.conjTranspose D = star D := by
    rw [← Matrix.star_eq_conjTranspose]
  have hUstarU : star (U : CMatrix a) * (U : CMatrix a) = 1 :=
    Unitary.coe_star_mul_self U
  change Matrix.conjTranspose ((U : CMatrix a) * D * star (U : CMatrix a)) *
      ((U : CMatrix a) * D * star (U : CMatrix a)) = 1
  calc
    Matrix.conjTranspose ((U : CMatrix a) * D * star (U : CMatrix a)) *
        ((U : CMatrix a) * D * star (U : CMatrix a)) =
        (U : CMatrix a) * (star D * D) * star (U : CMatrix a) := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
          rw [hstarUct, hDct, hUct]
          have hcollapse :
              star (U : CMatrix a) *
                  ((U : CMatrix a) * (D * star (U : CMatrix a))) =
                D * star (U : CMatrix a) := by
            calc
              star (U : CMatrix a) *
                  ((U : CMatrix a) * (D * star (U : CMatrix a))) =
                  (star (U : CMatrix a) * (U : CMatrix a)) *
                    (D * star (U : CMatrix a)) := by
                    rw [Matrix.mul_assoc]
              _ = 1 * (D * star (U : CMatrix a)) := by rw [hUstarU]
              _ = D * star (U : CMatrix a) := by rw [Matrix.one_mul]
          calc
            (U : CMatrix a) * (star D * star (U : CMatrix a)) *
                ((U : CMatrix a) * D * star (U : CMatrix a)) =
                (U : CMatrix a) * star D *
                  (star (U : CMatrix a) *
                    ((U : CMatrix a) * (D * star (U : CMatrix a)))) := by
                  noncomm_ring
            _ = (U : CMatrix a) * star D * (D * star (U : CMatrix a)) := by
                  rw [hcollapse]
            _ = (U : CMatrix a) * (star D * D) * star (U : CMatrix a) := by
                  noncomm_ring
    _ = (U : CMatrix a) * 1 * star (U : CMatrix a) := by rw [hDunit]
    _ = 1 := by simp
