-- Prove2me | Theorems.hex_77.hex_92.Thm_Nonadditivity_BlockGeometry_sup_lift
-- name    : Nonadditivity.BlockGeometry.sup_lift
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:02:40.83607+00:00
-- url     : https://prove2.me/theorems/7792dbb2-ba11-5aa8-897e-f3a34aec68e5
-- title:
--   Taking the sum of two coordinatewise lifted subspaces agrees with lifting their coordinatewise sums
-- statement:
--   Taking the sum of two coordinatewise lifted subspaces agrees with lifting their coordinatewise sums.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/BlockGeometry.lean#L61-L76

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

theorem Nonadditivity.BlockGeometry.sup_lift (S T : Fin n → Submodule (ZMod p) E) :
    lift S ⊔ lift T = lift (fun i => S i ⊔ T i) := by sorry
