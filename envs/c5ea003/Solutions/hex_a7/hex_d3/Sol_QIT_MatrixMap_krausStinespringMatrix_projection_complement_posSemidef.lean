-- Prove2me | solution 1 for QIT.MatrixMap.krausStinespringMatrix_projection_complement_posSemidef
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:29:55.388563+00:00
-- url     : https://prove2.me/submissions/54188235-d909-4349-bcb7-5ce9458b1125

import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.Basic
import Theorems.hex_60.hex_f2.Thm_QIT_MatrixMap_posSemidef_one_sub_of_posSemidef_idempotent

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





omit [Fintype a] [DecidableEq κ] in
/-- The Stinespring stack is an isometry exactly when the Kraus adjoint is
unital. -/
theorem krausStinespringMatrix_isometry_of_krausAdjoint_one
    (K : κ → Matrix b a ℂ) (hK : krausAdjoint K (1 : CMatrix b) = 1) :
    Matrix.conjTranspose (krausStinespringMatrix K) *
        krausStinespringMatrix K = (1 : CMatrix a) := by
  ext i j
  have hentry := congrFun (congrFun hK i) j
  simp only [krausAdjoint, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.one_apply] at hentry
  simp only [krausStinespringMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simpa [mul_comm] using hentry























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
    (K : κ → Matrix b a ℂ) (hK : krausAdjoint K (1 : CMatrix b) = 1) :
    (1 - krausStinespringMatrix K * Matrix.conjTranspose (krausStinespringMatrix K)
      ).PosSemidef := by
  let S : Matrix (b × κ) a ℂ := krausStinespringMatrix K
  have hS : Matrix.conjTranspose S * S = (1 : CMatrix a) := by
    simpa [S] using krausStinespringMatrix_isometry_of_krausAdjoint_one K hK
  have hPpos : (S * Matrix.conjTranspose S).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self (Matrix.conjTranspose S)
  have hPid : (S * Matrix.conjTranspose S) * (S * Matrix.conjTranspose S) =
      S * Matrix.conjTranspose S := by
    calc
      (S * Matrix.conjTranspose S) * (S * Matrix.conjTranspose S) =
          S * (Matrix.conjTranspose S * (S * Matrix.conjTranspose S)) := by
            exact Matrix.mul_assoc S (Matrix.conjTranspose S) (S * Matrix.conjTranspose S)
      _ = S * ((Matrix.conjTranspose S * S) * Matrix.conjTranspose S) := by
            exact congrArg (fun M => S * M)
              (Matrix.mul_assoc (Matrix.conjTranspose S) S (Matrix.conjTranspose S)).symm
      _ = S * ((1 : CMatrix a) * Matrix.conjTranspose S) := by
            exact congrArg (fun M : CMatrix a => S * (M * Matrix.conjTranspose S)) hS
      _ = S * Matrix.conjTranspose S := by
            exact congrArg (fun M => S * M)
              (Matrix.one_mul (Matrix.conjTranspose S))
  simpa [S] using
    posSemidef_one_sub_of_posSemidef_idempotent
      (S * Matrix.conjTranspose S) hPpos hPid
