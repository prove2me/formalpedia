-- Prove2me | Theorems.hex_7f.hex_6d.Thm_Nonadditivity_QueryMasks_update_of_projection
-- name    : Nonadditivity.QueryMasks.update_of_projection
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:22:11.064978+00:00
-- url     : https://prove2.me/theorems/7f6dedfe-0088-5dbc-858d-d4b8141634aa
-- title:
--   Update of projection (Query Masks)
-- statement:
--   Restoring a coordinate whose difference from a residual direction belongs to the core adjoins the span of that residual direction to the retained space.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/QueryMasks.lean#L23-L44

import Definitions.hex_56.hex_82.Def_CapacityGap_BlockGeometry
import Definitions.hex_ef.hex_cf.Def_CapacityGap_ResidualWords
import Definitions.hex_8e.hex_ba.Def_CapacityGap_CoreMaskTwirl
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Adding a fresh physical coordinate updates the geometric residual
support by its projected cyclic line, for the core and for every enlargement. -/

open Nonadditivity
open CoreCompletion ChartCore RandomForm SchurProjection
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {I S : Type*} [Fintype I] [LinearOrder I] [Fintype S] [DecidableEq S]

theorem Nonadditivity.QueryMasks.update_of_projection (B : LinearMap.BilinForm (ZMod p) (I → ZMod p))
    (S : Submodule (ZMod p) (I → ZMod p)) (b : I → Bool)
    (U : Submodule (ZMod p) (B.orthogonal S)) (hb : DualMask.retained b = CoreMaskTwirl.total B S U)
    (i : I) (v : B.orthogonal S) (h : Pi.single i (1:ZMod p)-v.val ∈ S) :
    DualMask.retained (Function.update b i true) = CoreMaskTwirl.total B S (U ⊔ Submodule.span (ZMod p) {v}) := by sorry
