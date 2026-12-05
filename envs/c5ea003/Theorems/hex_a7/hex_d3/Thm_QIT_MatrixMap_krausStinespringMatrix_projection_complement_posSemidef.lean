-- Prove2me | Theorems.hex_a7.hex_d3.Thm_QIT_MatrixMap_krausStinespringMatrix_projection_complement_posSemidef
-- name    : QIT.MatrixMap.krausStinespringMatrix_projection_complement_posSemidef
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:28:28.877795+00:00
-- url     : https://prove2.me/theorems/a7d30667-c77b-5dff-9659-371cbc29d1fa
-- title:
--   The Stinespring projection associated to a unital Kraus adjoint has a PSD
-- statement:
--   The Stinespring projection associated to a unital Kraus adjoint has a PSD
--   orthogonal complement. This is the projection-positivity core behind the
--   Kadison/variance step in the sandwiched Renyi variational route.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Core/Map.lean#L376-L404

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

theorem QIT.MatrixMap.krausStinespringMatrix_projection_complement_posSemidef
    (K : κ → Matrix b a ℂ) (hK : krausAdjoint K (1 : CMatrix b) = 1) :
    (1 - krausStinespringMatrix K * Matrix.conjTranspose (krausStinespringMatrix K)
      ).PosSemidef := by sorry
