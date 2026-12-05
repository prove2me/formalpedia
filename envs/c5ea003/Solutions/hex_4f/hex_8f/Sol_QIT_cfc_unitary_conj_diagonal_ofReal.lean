-- Prove2me | solution 1 for QIT.cfc_unitary_conj_diagonal_ofReal
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:45:12.557257+00:00
-- url     : https://prove2.me/submissions/020b6d63-1d5b-4150-ba3d-001eddcbf3df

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
import Theorems.hex_91.hex_b0.Thm_QIT_aeval_unitary_conj_diagonal_ofReal
import Theorems.hex_39.hex_d1.Thm_QIT_spectrum_real_unitary_conj_diagonal_ofReal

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
    (U : Matrix.unitaryGroup a ℂ) (d : a → ℝ) (f : ℝ → ℝ) :
    cfc f ((U : CMatrix a) * (Matrix.diagonal fun i => (d i : ℂ)) *
        star (U : CMatrix a)) =
      (U : CMatrix a) *
        Matrix.diagonal (fun i => ((f (d i) : ℝ) : ℂ)) *
        star (U : CMatrix a) := by
  classical
  obtain ⟨p, hp⟩ :=
    (Polynomial.exists_eval_eq_iff d (fun i => f (d i))).mpr (by
      intro i j hij
      simp [hij])
  calc
    cfc f ((U : CMatrix a) * (Matrix.diagonal fun i => (d i : ℂ)) *
        star (U : CMatrix a)) =
        cfc p.eval ((U : CMatrix a) * (Matrix.diagonal fun i => (d i : ℂ)) *
          star (U : CMatrix a)) := by
      apply cfc_congr
      intro x hx
      rw [spectrum_real_unitary_conj_diagonal_ofReal U d] at hx
      rcases hx with ⟨i, rfl⟩
      exact (hp i).symm
    _ = aeval ((U : CMatrix a) * (Matrix.diagonal fun i => (d i : ℂ)) *
          star (U : CMatrix a)) p := by
      exact cfc_polynomial (q := p)
        (a := ((U : CMatrix a) * (Matrix.diagonal fun i => (d i : ℂ)) *
          star (U : CMatrix a)))
        (ha := by
          let D : CMatrix a := Matrix.diagonal fun i => (d i : ℂ)
          have hDself : star D = D := by
            ext i j
            by_cases h : i = j
            · subst j
              simp [D, Matrix.diagonal]
            · have hji : j ≠ i := Ne.symm h
              simp [D, Matrix.diagonal, h, hji]
          rw [isSelfAdjoint_iff]
          change star ((U : CMatrix a) * D * star (U : CMatrix a)) =
            (U : CMatrix a) * D * star (U : CMatrix a)
          calc
            star ((U : CMatrix a) * D * star (U : CMatrix a))
                = star (star (U : CMatrix a)) * star D * star (U : CMatrix a) := by
                  simp [star_mul, Matrix.mul_assoc]
            _ = (U : CMatrix a) * D * star (U : CMatrix a) := by
                  rw [hDself]
                  simp)
    _ = (U : CMatrix a) *
        Matrix.diagonal (fun i => ((f (d i) : ℝ) : ℂ)) *
        star (U : CMatrix a) := by
      rw [aeval_unitary_conj_diagonal_ofReal U d p]
      ext i j
      simp [hp]
