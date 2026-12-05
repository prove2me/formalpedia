-- Prove2me | Definitions.hex_51.hex_a6.Def_QIT_Util_CMatrixCLM
-- name    : QIT_Util_CMatrixCLM
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:59:14.568431+00:00
-- url     : https://prove2.me/theorems/51a68045-1e8e-5c2c-a1c4-b31df43f9ae5
-- title:
--   Continuous linear maps on complex matrices
-- statement:
--   The canonical real- and complex-linear continuous maps on `CMatrix ι` that
--   recur across the analysis layers: entry extraction, conjugate transpose, and
--   the quadratic form `A ↦ x† A x`.  Consolidating them here removes the private
--   duplicates that previously lived in the unitary-twirl, Frank–Lieb scalar
--   operator, cq-guessing, and Petz-kernel modules.
--
--   The complex-linear entry-extraction map `A ↦ A i j`. The real-linear conjugate-transpose map `A ↦ A†`. The complex-linear quadratic form `A ↦ x† A x`.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Util/CMatrixCLM.lean

import Definitions.hex_5f.hex_60.Def_QIT_Util_Matrix
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.Basic

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/







/-!
# Continuous linear maps on complex matrices

The canonical real- and complex-linear continuous maps on `CMatrix ι` that
recur across the analysis layers: entry extraction, conjugate transpose, and
the quadratic form `A ↦ x† A x`.  Consolidating them here removes the private
duplicates that previously lived in the unitary-twirl, Frank–Lieb scalar
operator, cq-guessing, and Petz-kernel modules.
-/


open scoped ComplexOrder
open Matrix

namespace QIT

universe u

noncomputable section



/-- The complex-linear entry-extraction map `A ↦ A i j`. -/
noncomputable def cMatrixEntryCLM_complex {ι : Type u} [Fintype ι] [DecidableEq ι]
    (i j : ι) : CMatrix ι →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun A => A i j
       map_add' := by
        intro A B
        rfl
       map_smul' := by
        intro c A
        simp [Matrix.smul_apply] } :
      CMatrix ι →ₗ[ℂ] ℂ)

/-- The real-linear conjugate-transpose map `A ↦ A†`. -/
noncomputable def cMatrixConjTransposeCLM {ι : Type u} [Fintype ι] [DecidableEq ι] :
    CMatrix ι →L[ℝ] CMatrix ι :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun A => A.conjTranspose
       map_add' := by
        intro A B
        rw [Matrix.conjTranspose_add]
       map_smul' := by
        intro c A
        rw [Matrix.conjTranspose_smul]
        simp } :
      CMatrix ι →ₗ[ℝ] CMatrix ι)

/-- The complex-linear quadratic form `A ↦ x† A x`. -/
noncomputable def cMatrixQuadraticCLM {ι : Type u} [Fintype ι] [DecidableEq ι]
    (x : ι → ℂ) : CMatrix ι →L[ℂ] ℂ :=
  ∑ i, ∑ j, (star (x i) * x j) • cMatrixEntryCLM_complex (ι := ι) i j



end

end QIT


