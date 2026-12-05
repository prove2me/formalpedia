-- Prove2me | Theorems.hex_d8.hex_0b.Thm_QIT_MatrixMap_ofKraus_conjugated_apply
-- name    : QIT.MatrixMap.ofKraus_conjugated_apply
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:28:59.754478+00:00
-- url     : https://prove2.me/theorems/d80b6535-6d43-5807-9cd1-ac36516b8629
-- title:
--   Conjugating each Kraus operator on the output/input sides conjugates the
-- statement:
--   Conjugating each Kraus operator on the output/input sides conjugates the
--   corresponding Kraus map around the original map.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Core/Map.lean#L241-L257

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

theorem QIT.MatrixMap.ofKraus_conjugated_apply {κ : Type w} [Fintype κ]
    (K : κ → Matrix b a ℂ) (T : CMatrix b) (S X : CMatrix a) :
    ofKraus (fun k => T * K k * S) X =
      T * ofKraus K (S * X * star S) * star T := by sorry
