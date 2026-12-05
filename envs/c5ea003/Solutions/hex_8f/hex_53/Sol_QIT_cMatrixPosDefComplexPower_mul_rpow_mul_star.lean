-- Prove2me | solution 1 for QIT.cMatrixPosDefComplexPower_mul_rpow_mul_star
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:34:25.803432+00:00
-- url     : https://prove2.me/submissions/f4569044-0fe2-4da9-b96a-90ec2abfb4b4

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
    {A : CMatrix a} (hA : A.PosDef) (z : ℂ) (t : ℝ) :
    cMatrixPosDefComplexPower A hA z * CFC.rpow A t *
        star (cMatrixPosDefComplexPower A hA z) =
      CFC.rpow A (t + 2 * z.re) := by
  let U : Matrix.unitaryGroup a ℂ := hA.posSemidef.isHermitian.eigenvectorUnitary
  let d : a → ℝ := hA.posSemidef.isHermitian.eigenvalues
  let Z : CMatrix a :=
    Matrix.diagonal
      (fun i => Complex.exp (z * ((Real.log (d i) : ℝ) : ℂ)))
  let R : CMatrix a := Matrix.diagonal (fun i => ((d i ^ t : ℝ) : ℂ))
  have hdiag :
      Z * R * star Z =
        Matrix.diagonal (fun i => ((d i ^ (t + 2 * z.re) : ℝ) : ℂ)) := by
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
      have hmul :
          Complex.exp (z * ((Real.log (d i) : ℝ) : ℂ)) *
              ((d i ^ t : ℝ) : ℂ) *
              (starRingEnd ℂ)
                (Complex.exp (z * ((Real.log (d i) : ℝ) : ℂ))) =
            ((d i ^ (t + 2 * z.re) : ℝ) : ℂ) := by
        calc
          Complex.exp (z * ((Real.log (d i) : ℝ) : ℂ)) *
              ((d i ^ t : ℝ) : ℂ) *
              (starRingEnd ℂ)
                (Complex.exp (z * ((Real.log (d i) : ℝ) : ℂ))) =
              ((d i ^ t : ℝ) : ℂ) *
                (Complex.exp (z * ((Real.log (d i) : ℝ) : ℂ)) *
                  (starRingEnd ℂ)
                    (Complex.exp (z * ((Real.log (d i) : ℝ) : ℂ)))) := by
                ring
          _ = ((d i ^ t : ℝ) : ℂ) * ((d i ^ (2 * z.re) : ℝ) : ℂ) := by
                rw [mul_comm
                  (Complex.exp (z * ((Real.log (d i) : ℝ) : ℂ)))
                  ((starRingEnd ℂ)
                    (Complex.exp (z * ((Real.log (d i) : ℝ) : ℂ))))]
                rw [hstar_mul]
          _ = ((d i ^ t * d i ^ (2 * z.re) : ℝ) : ℂ) := by norm_num
          _ = ((d i ^ (t + 2 * z.re) : ℝ) : ℂ) := by
                rw [Real.rpow_add hpos]
      simpa [Z, R, Matrix.mul_apply, Matrix.diagonal, Matrix.conjTranspose_apply]
        using hmul
    · have hji : ¬ j = i := fun h => hij h.symm
      simp [Z, R, Matrix.mul_apply, Matrix.diagonal, hij, hji]
  have hUct : Matrix.conjTranspose (U : CMatrix a) = star (U : CMatrix a) := by
    rw [← Matrix.star_eq_conjTranspose]
  have hstarUct : Matrix.conjTranspose (star (U : CMatrix a)) = (U : CMatrix a) := by
    rw [← Matrix.star_eq_conjTranspose, star_star]
  have hZct : Matrix.conjTranspose Z = star Z := by
    rw [← Matrix.star_eq_conjTranspose]
  have hUstarU : star (U : CMatrix a) * (U : CMatrix a) = 1 :=
    Unitary.coe_star_mul_self U
  rw [cMatrix_rpow_eq_eigenbasis_diagonal hA.posSemidef t,
    cMatrix_rpow_eq_eigenbasis_diagonal hA.posSemidef (t + 2 * z.re)]
  change ((U : CMatrix a) * Z * star (U : CMatrix a)) *
      ((U : CMatrix a) * R * star (U : CMatrix a)) *
        Matrix.conjTranspose ((U : CMatrix a) * Z * star (U : CMatrix a)) =
      (U : CMatrix a) *
        Matrix.diagonal (fun i => ((d i ^ (t + 2 * z.re) : ℝ) : ℂ)) *
          star (U : CMatrix a)
  calc
    ((U : CMatrix a) * Z * star (U : CMatrix a)) *
        ((U : CMatrix a) * R * star (U : CMatrix a)) *
          Matrix.conjTranspose ((U : CMatrix a) * Z * star (U : CMatrix a)) =
        (U : CMatrix a) * (Z * R * star Z) * star (U : CMatrix a) := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
          rw [hstarUct, hZct, hUct]
          calc
            ((U : CMatrix a) * Z * star (U : CMatrix a)) *
                ((U : CMatrix a) * R * star (U : CMatrix a)) *
                  ((U : CMatrix a) * (star Z * star (U : CMatrix a))) =
                ((U : CMatrix a) * Z * (star (U : CMatrix a) * (U : CMatrix a))) *
                  R * (star (U : CMatrix a) * (U : CMatrix a)) *
                    star Z * star (U : CMatrix a) := by
                  noncomm_ring
            _ = (U : CMatrix a) * (Z * R * star Z) * star (U : CMatrix a) := by
                  rw [hUstarU]
                  simp [Matrix.mul_assoc]
    _ = (U : CMatrix a) *
        Matrix.diagonal (fun i => ((d i ^ (t + 2 * z.re) : ℝ) : ℂ)) *
          star (U : CMatrix a) := by rw [hdiag]
