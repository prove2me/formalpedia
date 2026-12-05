-- Prove2me | solution 1 for QIT.MatrixMap.krausStinespring_observable_conjTranspose_mul
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:28:52.12447+00:00
-- url     : https://prove2.me/submissions/f9265579-a945-40bb-af50-2b361dfff6bc

import Definitions.hex_b4.hex_d8.Def_QIT_Core_Map
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.Basic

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

omit [DecidableEq b] in

theorem solution
    (E : CMatrix b) :
    Matrix.conjTranspose (Matrix.kronecker E (1 : CMatrix κ)) *
        Matrix.kronecker E (1 : CMatrix κ) =
      Matrix.kronecker (Matrix.conjTranspose E * E) (1 : CMatrix κ) := by
  have hct :
      Matrix.conjTranspose (Matrix.kronecker E (1 : CMatrix κ)) =
        Matrix.kronecker (Matrix.conjTranspose E) (Matrix.conjTranspose (1 : CMatrix κ)) := by
    simpa [Matrix.kronecker] using Matrix.conjTranspose_kronecker E (1 : CMatrix κ)
  calc
    Matrix.conjTranspose (Matrix.kronecker E (1 : CMatrix κ)) *
        Matrix.kronecker E (1 : CMatrix κ) =
        Matrix.kronecker (Matrix.conjTranspose E) (Matrix.conjTranspose (1 : CMatrix κ)) *
          Matrix.kronecker E (1 : CMatrix κ) := by
            rw [hct]
    _ = Matrix.kronecker (Matrix.conjTranspose E * E)
        (Matrix.conjTranspose (1 : CMatrix κ) * (1 : CMatrix κ)) := by
            exact (Matrix.mul_kronecker_mul (Matrix.conjTranspose E) E
              (Matrix.conjTranspose (1 : CMatrix κ)) (1 : CMatrix κ)).symm
    _ = Matrix.kronecker (Matrix.conjTranspose E * E) (1 : CMatrix κ) := by
            simp
