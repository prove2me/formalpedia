-- Prove2me | Theorems.hex_e1.hex_29.Thm_Nonadditivity_DualMask_uniform_onto
-- name    : Nonadditivity.DualMask.uniform_onto
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:16:31.436267+00:00
-- url     : https://prove2.me/theorems/e129710b-cd54-5e68-8b53-bf9e4af9f4f6
-- title:
--   Uniform averaging over redundant coordinate masks is exactly uniform
-- statement:
--   Uniform averaging over redundant coordinate masks is exactly uniform
--   on the image, including the trivial group.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/DualMask.lean#L83-L108

import Definitions.hex_2e.hex_5b.Def_CapacityGap_DualMask
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Projection
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Physical displacement coordinates for the masked channel, with its Heisenberg sign. -/

open Nonadditivity
open Nonadditivity.DualMask
open Finset CoreTensor Channels
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {I d : Type*} [Fintype I] [DecidableEq I] [Fintype d] [DecidableEq d] [Nonempty d]
local notation "E" => I → ZMod p

theorem Nonadditivity.DualMask.uniform_onto {G H : Type*} [AddGroup G] [AddGroup H] [Fintype G] [Fintype H]
    (s : G →+ H) (hs : Function.Surjective s) (F : H → ℂ) :
    (∑ g, F (s g))/(Fintype.card G : ℂ) = (∑ h, F h)/(Fintype.card H : ℂ) := by sorry
