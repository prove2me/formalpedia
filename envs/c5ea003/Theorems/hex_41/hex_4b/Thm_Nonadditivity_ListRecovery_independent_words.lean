-- Prove2me | Theorems.hex_41.hex_4b.Thm_Nonadditivity_ListRecovery_independent_words
-- name    : Nonadditivity.ListRecovery.independent_words
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:18:17.373599+00:00
-- url     : https://prove2.me/theorems/414bc0d0-5d8a-5131-8131-84786330844d
-- title:
--   More than `p^k` words contain a linearly independent `k`-tuple
-- statement:
--   More than `p^k` words contain a linearly independent `k`-tuple.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/ListRecovery.lean#L21-L45

import Definitions.hex_17.hex_52.Def_CapacityGap_ListRecovery
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Sqrt
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-! List recovery for the uniform linear rectangle appearing after Schur
complementation of an alternating form. All counts are finite. -/

open Nonadditivity
open Nonadditivity.ListRecovery

open Finset

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
variable [Fintype V]

theorem Nonadditivity.ListRecovery.independent_words (S : Finset V) (k : ℕ) (h : Fintype.card K ^ k < S.card) :
    ∃ x : Fin k → V, LinearIndependent K x ∧ ∀ j, x j ∈ S := by sorry
