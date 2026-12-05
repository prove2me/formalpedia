-- Prove2me | solution 1 for QIT.cMatrix_rpow_unitary_conj_diagonal_ofReal
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:46:07.13417+00:00
-- url     : https://prove2.me/submissions/5b289ae2-e195-4ef2-8939-da217990088a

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
import Theorems.hex_4f.hex_8f.Thm_QIT_cfc_unitary_conj_diagonal_ofReal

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
    (U : Matrix.unitaryGroup a ℂ) (d : a → ℝ) (hd : ∀ i, 0 ≤ d i) (s : ℝ) :
    CFC.rpow ((U : CMatrix a) * (Matrix.diagonal fun i => (d i : ℂ)) *
        star (U : CMatrix a)) s =
      (U : CMatrix a) *
        Matrix.diagonal (fun i => ((d i ^ s : ℝ) : ℂ)) *
        star (U : CMatrix a) := by
  change (((U : CMatrix a) * (Matrix.diagonal fun i => (d i : ℂ)) *
        star (U : CMatrix a)) ^ s) =
      (U : CMatrix a) *
        Matrix.diagonal (fun i => ((d i ^ s : ℝ) : ℂ)) *
        star (U : CMatrix a)
  have hdiag : (Matrix.diagonal fun i => (d i : ℂ) : CMatrix a).PosSemidef :=
    Matrix.PosSemidef.diagonal (d := fun i => (d i : ℂ)) (by
      intro i
      change (0 : ℂ) ≤ (d i : ℂ)
      exact_mod_cast hd i)
  have hnonneg :
      0 ≤ ((U : CMatrix a) * (Matrix.diagonal fun i => (d i : ℂ)) *
        star (U : CMatrix a)) :=
    Matrix.nonneg_iff_posSemidef.mpr
      (hdiag.mul_mul_conjTranspose_same (U : CMatrix a))
  rw [CFC.rpow_eq_cfc_real
    (a := ((U : CMatrix a) * (Matrix.diagonal fun i => (d i : ℂ)) *
      star (U : CMatrix a))) (y := s) hnonneg]
  exact cfc_unitary_conj_diagonal_ofReal U d (fun x => x ^ s)
