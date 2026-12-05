-- Prove2me | solution 1 for QIT.cMatrixPosDefComplexPower_star_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:34:32.842599+00:00
-- url     : https://prove2.me/submissions/3ae09d7c-7065-48f5-b9cd-68bb69c4f434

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

namespace QIT

universe u v

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]























namespace Matrix

























variable {r : Type v} [Fintype r] [DecidableEq r]











end Matrix













































/-- Real powers of a PSD matrix are diagonalized by the same eigenbasis, with
entrywise real powers of the eigenvalues. -/
theorem cMatrix_rpow_eq_eigenbasis_diagonal
    {A : CMatrix a} (hA : A.PosSemidef) (s : ℝ) :
    CFC.rpow A s =
      (hA.isHermitian.eigenvectorUnitary : CMatrix a) *
        Matrix.diagonal (fun i => ((hA.isHermitian.eigenvalues i ^ s : ℝ) : ℂ)) *
          star (hA.isHermitian.eigenvectorUnitary : CMatrix a) := by
  change A ^ s =
      (hA.isHermitian.eigenvectorUnitary : CMatrix a) *
        Matrix.diagonal (fun i => ((hA.isHermitian.eigenvalues i ^ s : ℝ) : ℂ)) *
          star (hA.isHermitian.eigenvectorUnitary : CMatrix a)
  rw [CFC.rpow_eq_cfc_real (a := A) (y := s)
    (ha := Matrix.nonneg_iff_posSemidef.mpr hA)]
  rw [hA.isHermitian.cfc_eq]
  simp [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Function.comp_def]


























namespace State

variable {b : Type v} [Fintype b] [DecidableEq b]





end State





















section RpowContinuity

open scoped Matrix.Norms.L2Operator



























end RpowContinuity








































































































namespace SchattenOrder



















end SchattenOrder











































































































































end

end QIT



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
    {A : CMatrix a} (hA : A.PosDef) (z : ℂ) :
    star (cMatrixPosDefComplexPower A hA z) *
        cMatrixPosDefComplexPower A hA z =
      CFC.rpow A (2 * z.re) := by
  let U : Matrix.unitaryGroup a ℂ := hA.posSemidef.isHermitian.eigenvectorUnitary
  let d : a → ℝ := hA.posSemidef.isHermitian.eigenvalues
  let D : CMatrix a :=
    Matrix.diagonal
      (fun i => Complex.exp (z * ((Real.log (d i) : ℝ) : ℂ)))
  have hDpow :
      star D * D =
        Matrix.diagonal (fun i => ((d i ^ (2 * z.re) : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      have hpos : 0 < d i := hA.eigenvalues_pos i
      have harg_re : (z * ((Real.log (d i) : ℝ) : ℂ)).re = z.re * Real.log (d i) := by
        simp [Complex.mul_re]
      have hnormSq :
          Complex.normSq (Complex.exp (z * ((Real.log (d i) : ℝ) : ℂ))) =
            d i ^ (2 * z.re) := by
        rw [Complex.normSq_eq_norm_sq, Complex.norm_exp, harg_re]
        calc
          (Real.exp (z.re * Real.log (d i))) ^ 2 =
              Real.exp (Real.log (d i) * (2 * z.re)) := by
                rw [sq, ← Real.exp_add]
                congr 1
                ring
          _ = d i ^ (2 * z.re) := by
                rw [Real.rpow_def_of_pos hpos]
      have hstar_mul :
          (starRingEnd ℂ) (Complex.exp (z * ((Real.log (d i) : ℝ) : ℂ))) *
              Complex.exp (z * ((Real.log (d i) : ℝ) : ℂ)) =
            ((d i ^ (2 * z.re) : ℝ) : ℂ) := by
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
      ((U : CMatrix a) * D * star (U : CMatrix a)) = CFC.rpow A (2 * z.re)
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
    _ = (U : CMatrix a) *
          Matrix.diagonal (fun i => ((d i ^ (2 * z.re) : ℝ) : ℂ)) *
            star (U : CMatrix a) := by rw [hDpow]
    _ = CFC.rpow A (2 * z.re) := by
          rw [cMatrix_rpow_eq_eigenbasis_diagonal hA.posSemidef (2 * z.re)]
