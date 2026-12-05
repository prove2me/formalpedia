-- Prove2me | Theorems.hex_76.hex_96.Thm_Nonadditivity_Collision_erase_sum
-- name    : Nonadditivity.Collision.erase_sum
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:11:27.265887+00:00
-- url     : https://prove2.me/theorems/7696193b-a5d5-56f8-b630-d6f5dd9e7874
-- title:
--   Counting the equal-size fibers of coordinate erasure
-- statement:
--   Counting the equal-size fibers of coordinate erasure.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/Collision.lean#L80-L108

import Definitions.hex_4a.hex_56.Def_CapacityGap_Collision
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The common classical law for conditional collision scores

For positive `X`, the pointwise weights are Hilbert–Schmidt overlaps with
unitary translates of `X`. The same weights work for every coordinate
subgroup, including subgroups related by successive mask enlargements. -/


open Nonadditivity
open Nonadditivity.Collision
open Channels
open scoped Matrix ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d]











variable {p m : ℕ} [NeZero p]
local notation "V" => Fin m → ZMod p

theorem Nonadditivity.Collision.erase_sum (A : Finset (Fin m)) (f : V → ℝ) :
    (∑ y, f (MaskAction.erase (fun i => decide (i ∈ A)) y)) =
      (p:ℝ)^A.card * ∑ y, if ∀ i ∈ A, y i = 0 then f y else 0 := by sorry
