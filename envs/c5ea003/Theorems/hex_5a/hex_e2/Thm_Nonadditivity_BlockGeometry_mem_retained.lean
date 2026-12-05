-- Prove2me | Theorems.hex_5a.hex_e2.Thm_Nonadditivity_BlockGeometry_mem_retained
-- name    : Nonadditivity.BlockGeometry.mem_retained
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:02:39.131016+00:00
-- url     : https://prove2.me/theorems/5ae2a40d-23c5-5961-af9c-4294844136ca
-- title:
--   A vector belongs to the retained coordinate subspace exactly when it vanishes on every omitted coordinate
-- statement:
--   A vector belongs to the retained coordinate subspace exactly when it vanishes on every omitted coordinate.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/BlockGeometry.lean#L78-L94

import Definitions.hex_56.hex_82.Def_CapacityGap_BlockGeometry
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Projection
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Coordinate subspaces, annihilators and completed cores for repeated uses of a fixed form. -/

open Nonadditivity
open Nonadditivity.BlockGeometry
open Finset BlockCoordinates
open scoped Classical Matrix
variable {p n m : ℕ} [Fact p.Prime]
local notation "E" => Fin m → ZMod p
local notation "F" => Fin (n*m) → ZMod p

theorem Nonadditivity.BlockGeometry.mem_retained {I : Type*} [Fintype I] [DecidableEq I] (b : I → Bool) (v : I → ZMod p) :
    v ∈ DualMask.retained b ↔ ∀ i, b i=false → v i=0 := by sorry
