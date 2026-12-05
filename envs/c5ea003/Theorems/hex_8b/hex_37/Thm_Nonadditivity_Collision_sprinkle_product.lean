-- Prove2me | Theorems.hex_8b.hex_37.Thm_Nonadditivity_Collision_sprinkle_product
-- name    : Nonadditivity.Collision.sprinkle_product
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:11:57.303815+00:00
-- url     : https://prove2.me/theorems/8b371ca1-d041-56fb-8257-a96c389105e4
-- title:
--   Exchanging the mask and word averages gives a product conditional on the
-- statement:
--   Exchanging the mask and word averages gives a product conditional on the
--   word. The word coordinates may be arbitrarily correlated.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/Collision.lean#L204-L223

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


namespace Nonadditivity.Collision
open Channels
open scoped Matrix ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d]











variable {p m : ℕ} [NeZero p]
local notation "V" => Fin m → ZMod p









end Nonadditivity.Collision

open Nonadditivity
open Nonadditivity.Collision



variable {m : ℕ} {Y : Type*} [Fintype Y]

theorem Nonadditivity.Collision.sprinkle_product (s h : ℝ) (μ : Y → ℝ) (zeroAt : Y → Fin m → Bool) :
    (∑ b : Fin m → Bool, Tilt.maskMass s b *
      ∑ y, μ y * ∏ i, (if b i then (if zeroAt y i then h else 0) else 1)) =
    ∑ y, μ y * ∏ i, (1+s*((if zeroAt y i then h else 0)-1)) := by sorry
