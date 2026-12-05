-- Prove2me | Theorems.hex_93.hex_ea.Thm_Nonadditivity_MaskWords_retained_split
-- name    : Nonadditivity.MaskWords.retained_split
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:19:45.354518+00:00
-- url     : https://prove2.me/theorems/93eafe40-fa1f-5606-8c5f-883d05c8ed37
-- title:
--   Retained split (Mask Words)
-- statement:
--   If a mask retains just the core and column coordinates, its retained space is the sum of the core space and the span of the column directions.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/MaskWords.lean#L47-L62

import Definitions.hex_c5.hex_72.Def_CapacityGap_MaskWords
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

/-! Retained coordinate masks are exactly a completed core plus the projected Schur words. -/

open Nonadditivity
open Nonadditivity.MaskWords
open Finset RandomForm SchurProjection ChartWords
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {I S A : Type*} [Fintype I] [LinearOrder I]
  [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
variable (J : UpperPairs I → ZMod p) (core : S ↪ I) (col : A ↪ I)
local notation "P" => coreSpan (K:=ZMod p) core

theorem Nonadditivity.MaskWords.retained_split (mask : I → Bool) (hm : ∀ i, mask i=true ↔ i∈Set.range core ∨ i∈Set.range col) :
    DualMask.retained (p:=p) mask=P ⊔ coreSpan col := by sorry
