-- Prove2me | solution 1 for QIT.MatrixMap.krausAdjoint_conjTranspose_mul_self_le_of_krausAdjoint_one
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:30:24.625027+00:00
-- url     : https://prove2.me/submissions/eb9e0902-9774-4a91-816d-a0582cd80c2d

import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.Basic
import Theorems.hex_a7.hex_d3.Thm_QIT_MatrixMap_krausStinespringMatrix_projection_complement_posSemidef
import Theorems.hex_87.hex_ba.Thm_QIT_MatrixMap_krausStinespring_observable_conjTranspose_mul

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/





/-!
# Matrix maps

Finite-dimensional linear maps between matrix spaces. The Choi matrix is the
finite-dimensional representation used to state complete positivity, following
the finite-resource Choi characterization and inverse formula
[Tomamichel2015FiniteResources, prelim.tex:915-931].
-/


open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v w x y

noncomputable section

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]



namespace MatrixMap

















































section KrausKadison

variable {κ : Type w} [Fintype κ] [DecidableEq κ]









omit [Fintype a] [DecidableEq a] [DecidableEq b] in
/-- Kraus Heisenberg adjoints are Stinespring compressions. -/
theorem krausAdjoint_eq_stinespring
    (K : κ → Matrix b a ℂ) (E : CMatrix b) :
    krausAdjoint K E =
      Matrix.conjTranspose (krausStinespringMatrix K) *
        Matrix.kronecker E (1 : CMatrix κ) *
          krausStinespringMatrix K := by
  ext i j
  simp [krausAdjoint, krausStinespringMatrix, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Finset.mul_sum, mul_comm]
  rw [Finset.sum_comm]





/-- Positivity of the Stinespring variance term
`(T S)ᴴ (I - S Sᴴ) (T S)`.

Together with the Stinespring compression identity, this is the positive part of
Kadison's inequality for unital Kraus adjoints. -/
theorem krausStinespring_varianceTerm_posSemidef
    (K : κ → Matrix b a ℂ) (hK : krausAdjoint K (1 : CMatrix b) = 1)
    (T : CMatrix (b × κ)) :
    (Matrix.conjTranspose (T * krausStinespringMatrix K) *
        (1 - krausStinespringMatrix K * Matrix.conjTranspose (krausStinespringMatrix K)) *
          (T * krausStinespringMatrix K)).PosSemidef := by
  exact Matrix.PosSemidef.conjTranspose_mul_mul_same
    (krausStinespringMatrix_projection_complement_posSemidef K hK)
    (T * krausStinespringMatrix K)













end KrausKadison











variable {c : Type w}
variable [Fintype c] [DecidableEq c]







variable {c : Type w} {d : Type x}
variable [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]













end MatrixMap

end

end QIT



/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/





/-!
# Matrix maps

Finite-dimensional linear maps between matrix spaces. The Choi matrix is the
finite-dimensional representation used to state complete positivity, following
the finite-resource Choi characterization and inverse formula
[Tomamichel2015FiniteResources, prelim.tex:915-931].
-/



open scoped ComplexOrder MatrixOrder

open QIT

universe u v w x y



variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]



open QIT
open QIT.MatrixMap



















































variable {κ : Type w} [Fintype κ] [DecidableEq κ]

theorem solution
    (K : κ → Matrix b a ℂ) (hK : krausAdjoint K (1 : CMatrix b) = 1)
    (E : CMatrix b) :
    Matrix.conjTranspose (krausAdjoint K E) * krausAdjoint K E ≤
      krausAdjoint K (Matrix.conjTranspose E * E) := by
  let S : Matrix (b × κ) a ℂ := krausStinespringMatrix K
  let T : CMatrix (b × κ) := Matrix.kronecker E (1 : CMatrix κ)
  have hTstarT :
      Matrix.conjTranspose T * T =
        Matrix.kronecker (Matrix.conjTranspose E * E) (1 : CMatrix κ) := by
    simpa [T] using krausStinespring_observable_conjTranspose_mul (κ := κ) E
  have hmain :
      (Matrix.conjTranspose (T * S) * (1 - S * Matrix.conjTranspose S) * (T * S)
        ).PosSemidef := by
    simpa [S] using krausStinespring_varianceTerm_posSemidef K hK T
  have hdiff :
      krausAdjoint K (Matrix.conjTranspose E * E) -
          Matrix.conjTranspose (krausAdjoint K E) * krausAdjoint K E =
        Matrix.conjTranspose (T * S) * (1 - S * Matrix.conjTranspose S) * (T * S) := by
    calc
      krausAdjoint K (Matrix.conjTranspose E * E) -
          Matrix.conjTranspose (krausAdjoint K E) * krausAdjoint K E =
          (Matrix.conjTranspose S * (Matrix.conjTranspose T * T) * S) -
            Matrix.conjTranspose (Matrix.conjTranspose S * T * S) *
              (Matrix.conjTranspose S * T * S) := by
            rw [krausAdjoint_eq_stinespring K (Matrix.conjTranspose E * E),
              krausAdjoint_eq_stinespring K E]
            change Matrix.conjTranspose S *
                Matrix.kronecker (Matrix.conjTranspose E * E) (1 : CMatrix κ) * S -
                Matrix.conjTranspose (Matrix.conjTranspose S * T * S) *
                  (Matrix.conjTranspose S * T * S) =
                Matrix.conjTranspose S * (Matrix.conjTranspose T * T) * S -
                Matrix.conjTranspose (Matrix.conjTranspose S * T * S) *
                  (Matrix.conjTranspose S * T * S)
            rw [← hTstarT]
      _ = Matrix.conjTranspose S * Matrix.conjTranspose T *
            (1 - S * Matrix.conjTranspose S) * T * S := by
            simp [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul]
      _ = Matrix.conjTranspose (T * S) * (1 - S * Matrix.conjTranspose S) *
            (T * S) := by
            rw [Matrix.conjTranspose_mul]
            simp [Matrix.mul_assoc]
  rw [Matrix.le_iff, hdiff]
  exact hmain
