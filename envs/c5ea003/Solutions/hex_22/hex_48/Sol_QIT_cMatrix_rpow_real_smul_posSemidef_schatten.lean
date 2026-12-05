-- Prove2me | solution 1 for QIT.cMatrix_rpow_real_smul_posSemidef_schatten
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:46:39.681041+00:00
-- url     : https://prove2.me/submissions/3c789227-c21f-4a08-9120-fe43092694a2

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
import Theorems.hex_bd.hex_6d.Thm_QIT_cMatrix_rpow_unitary_conj_diagonal_ofReal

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








































































namespace QIT.State

variable {b : Type v} [Fintype b] [DecidableEq b]





end QIT.State





















section RpowContinuity

open scoped Matrix.Norms.L2Operator



























end RpowContinuity

theorem solution
    {A : CMatrix a} (hA : A.PosSemidef) {lambda s : ℝ} (hlambda : 0 ≤ lambda) :
    CFC.rpow (lambda • A : CMatrix a) s =
      (lambda ^ s : ℝ) • CFC.rpow A s := by
  let U : Matrix.unitaryGroup a ℂ := hA.isHermitian.eigenvectorUnitary
  let d : a → ℝ := hA.isHermitian.eigenvalues
  have hd : ∀ i, 0 ≤ d i := fun i => hA.eigenvalues_nonneg i
  have hA_spec :
      A = (U : CMatrix a) * (Matrix.diagonal fun i => (d i : ℂ)) *
        star (U : CMatrix a) := by
    simpa [U, d, Matrix.IsHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
      using hA.isHermitian.spectral_theorem
  have hscaled_spec :
      (lambda • A : CMatrix a) =
        (U : CMatrix a) *
          (Matrix.diagonal fun i => ((lambda * d i : ℝ) : ℂ)) *
            star (U : CMatrix a) := by
    rw [hA_spec]
    have hdiag :
        (lambda • (Matrix.diagonal fun i => (d i : ℂ)) : CMatrix a) =
          Matrix.diagonal fun i => ((lambda * d i : ℝ) : ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp [Matrix.smul_apply]
      · simp [Matrix.smul_apply, Matrix.diagonal, hij]
    calc
      (lambda • (((U : CMatrix a) *
          (Matrix.diagonal fun i => (d i : ℂ))) * star (U : CMatrix a)) :
          CMatrix a)
          = (lambda • ((U : CMatrix a) *
              (Matrix.diagonal fun i => (d i : ℂ))) : CMatrix a) *
                star (U : CMatrix a) := by
              rw [Matrix.smul_mul]
      _ = ((U : CMatrix a) *
              (lambda • (Matrix.diagonal fun i => (d i : ℂ)) : CMatrix a)) *
                star (U : CMatrix a) := by
              rw [Matrix.mul_smul]
      _ = (U : CMatrix a) *
          (Matrix.diagonal fun i => ((lambda * d i : ℝ) : ℂ)) *
            star (U : CMatrix a) := by
              rw [hdiag]
  have hscaled_nonneg : ∀ i, 0 ≤ lambda * d i := fun i =>
    mul_nonneg hlambda (hd i)
  rw [hscaled_spec]
  rw [cMatrix_rpow_unitary_conj_diagonal_ofReal U (fun i => lambda * d i)
    hscaled_nonneg s]
  rw [cMatrix_rpow_eq_eigenbasis_diagonal hA s]
  have hdiag_pow :
      Matrix.diagonal (fun i => (((lambda * d i) ^ s : ℝ) : ℂ)) =
        ((lambda ^ s : ℝ) •
          Matrix.diagonal (fun i => ((d i ^ s : ℝ) : ℂ)) : CMatrix a) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.smul_apply, Real.mul_rpow hlambda (hd _)]
    · simp [Matrix.smul_apply, Matrix.diagonal, hij]
  rw [hdiag_pow]
  calc
    (U : CMatrix a) *
          (((lambda ^ s : ℝ) •
            Matrix.diagonal (fun i => ((d i ^ s : ℝ) : ℂ)) : CMatrix a)) *
        star (U : CMatrix a)
        = ((lambda ^ s : ℝ) •
            ((U : CMatrix a) *
              Matrix.diagonal (fun i => ((d i ^ s : ℝ) : ℂ))) : CMatrix a) *
            star (U : CMatrix a) := by
          rw [Matrix.mul_smul]
    _ = ((lambda ^ s : ℝ) •
          (((U : CMatrix a) *
            Matrix.diagonal (fun i => ((d i ^ s : ℝ) : ℂ))) *
              star (U : CMatrix a)) : CMatrix a) := by
          rw [Matrix.smul_mul]
