-- Prove2me | Theorems.hex_87.hex_ba.Thm_QIT_MatrixMap_krausStinespring_observable_conjTranspose_mul
-- name    : QIT.MatrixMap.krausStinespring_observable_conjTranspose_mul
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:28:43.605393+00:00
-- url     : https://prove2.me/theorems/87ba9069-2c37-585b-a7c4-3874adafdd09
-- title:
--   Multiplying a Stinespring block observable by its adjoint multiplies the
-- statement:
--   Multiplying a Stinespring block observable by its adjoint multiplies the
--   observed operators in the same order.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Core/Map.lean#L461-L484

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

theorem QIT.MatrixMap.krausStinespring_observable_conjTranspose_mul
    (E : CMatrix b) :
    Matrix.conjTranspose (Matrix.kronecker E (1 : CMatrix κ)) *
        Matrix.kronecker E (1 : CMatrix κ) =
      Matrix.kronecker (Matrix.conjTranspose E * E) (1 : CMatrix κ) := by sorry
