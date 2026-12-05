-- Prove2me | Theorems.hex_75.hex_d6.Thm_QIT_ReferenceIsometry_exists_eq_mul_transpose_of_mul_conjTranspose_eq
-- name    : QIT.ReferenceIsometry.exists_eq_mul_transpose_of_mul_conjTranspose_eq
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:30:20.166685+00:00
-- url     : https://prove2.me/theorems/75d66157-5852-57eb-9d4a-96bf79bb11fc
-- title:
--   Equal target-row Gram matrices give a reference-side matrix isometry
-- statement:
--   Equal target-row Gram matrices give a reference-side matrix isometry
--   factoring the second amplitude matrix through the first.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/States/Purification/GramFactorization.lean#L68-L116

import Definitions.hex_36.hex_ea.Def_QIT_States_Purification_PartialIsometry
import Definitions.hex_1f.hex_99.Def_QIT_States_Purification_ReferenceIsometry
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.Basic

namespace QIT.LinearIsometry
end QIT.LinearIsometry

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/







/-!
# Gram-factorization bridge

This module isolates the corrected matrix bridge needed by the purification
equivalence route registered from [Wilde2011Qst, qit-notes.tex:10320-10338]
and [Gour2024Resources, BookQRT.tex:2051-2069].

The abstract theorem factors maps with equal target-side Gram operators.  The
matrix theorem uses the `PureVector.amplitudeMatrix` convention from
`QIT.States.Purification.Gram`, where amplitudes are target rows and reference
columns, so the target Gram matrix is `A * Aᴴ`.
-/



open QIT



namespace QIT.LinearMap

open Module

variable {E₁ E₂ F : Type*}
variable [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [FiniteDimensional ℂ E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [FiniteDimensional ℂ E₂]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]



end QIT.LinearMap

open QIT
open QIT.ReferenceIsometry

open Module

variable {a r₁ r₂ : Type*}
variable [Fintype a] [DecidableEq a]
variable [Fintype r₁] [DecidableEq r₁]
variable [Fintype r₂] [DecidableEq r₂]

theorem QIT.ReferenceIsometry.exists_eq_mul_transpose_of_mul_conjTranspose_eq
    (A : Matrix a r₁ ℂ) (B : Matrix a r₂ ℂ)
    (hGram : A * Matrix.conjTranspose A = B * Matrix.conjTranspose B)
    (hcard : Fintype.card r₁ ≤ Fintype.card r₂) :
    ∃ V : ReferenceIsometry r₁ r₂, B = A * Matrix.transpose V.matrix := by sorry
