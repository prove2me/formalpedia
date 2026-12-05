-- Prove2me | Theorems.hex_60.hex_f2.Thm_QIT_MatrixMap_posSemidef_one_sub_of_posSemidef_idempotent
-- name    : QIT.MatrixMap.posSemidef_one_sub_of_posSemidef_idempotent
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:29:11.456898+00:00
-- url     : https://prove2.me/theorems/60f25290-245c-55d7-a470-d754f0e755de
-- title:
--   A PSD idempotent has PSD complement
-- statement:
--   A PSD idempotent has PSD complement.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Core/Map.lean#L330-L353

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

theorem QIT.MatrixMap.posSemidef_one_sub_of_posSemidef_idempotent
    {ι : Type*} [Fintype ι] [DecidableEq ι] (P : CMatrix ι)
    (hPpos : P.PosSemidef) (hPid : P * P = P) :
    (1 - P).PosSemidef := by sorry
