-- Prove2me | Theorems.hex_bb.hex_0e.Thm_QIT_MatrixMap_krausAdjoint_conjTranspose_mul_self_le_of_krausAdjoint_one
-- name    : QIT.MatrixMap.krausAdjoint_conjTranspose_mul_self_le_of_krausAdjoint_one
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:30:02.462292+00:00
-- url     : https://prove2.me/theorems/bb0ea5cd-e74d-58ec-b562-fe645dc3d183
-- title:
--   Kadison-Schwarz inequality for a unital Kraus Heisenberg adjoint:
-- statement:
--   Kadison-Schwarz inequality for a unital Kraus Heisenberg adjoint:
--   `Φ†(E)ᴴ Φ†(E) ≤ Φ†(EᴴE)` for arbitrary `E`.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Core/Map.lean#L486-L531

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

theorem QIT.MatrixMap.krausAdjoint_conjTranspose_mul_self_le_of_krausAdjoint_one
    (K : κ → Matrix b a ℂ) (hK : krausAdjoint K (1 : CMatrix b) = 1)
    (E : CMatrix b) :
    Matrix.conjTranspose (krausAdjoint K E) * krausAdjoint K E ≤
      krausAdjoint K (Matrix.conjTranspose E * E) := by sorry
