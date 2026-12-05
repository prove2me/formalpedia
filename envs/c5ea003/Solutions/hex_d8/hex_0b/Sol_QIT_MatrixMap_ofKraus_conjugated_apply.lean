-- Prove2me | solution 1 for QIT.MatrixMap.ofKraus_conjugated_apply
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:29:08.69475+00:00
-- url     : https://prove2.me/submissions/105bbf6b-0da7-4ae9-b29f-e2fc8ec0eebd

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

theorem solution {κ : Type w} [Fintype κ]
    (K : κ → Matrix b a ℂ) (T : CMatrix b) (S X : CMatrix a) :
    ofKraus (fun k => T * K k * S) X =
      T * ofKraus K (S * X * star S) * star T := by
  change (∑ k, (T * K k * S) * X * Matrix.conjTranspose (T * K k * S)) =
    T * (∑ k, K k * (S * X * star S) * Matrix.conjTranspose (K k)) * star T
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  have hTct : Matrix.conjTranspose T = star T := by
    rw [← Matrix.star_eq_conjTranspose]
  have hSct : Matrix.conjTranspose S = star S := by
    rw [← Matrix.star_eq_conjTranspose]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hSct, hTct]
  simp [Matrix.mul_assoc]
