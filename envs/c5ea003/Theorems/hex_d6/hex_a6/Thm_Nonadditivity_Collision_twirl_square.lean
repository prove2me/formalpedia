-- Prove2me | Theorems.hex_d6.hex_a6.Thm_Nonadditivity_Collision_twirl_square
-- name    : Nonadditivity.Collision.twirl_square
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:11:57.244613+00:00
-- url     : https://prove2.me/theorems/d6a64425-6cee-5105-9298-26c83d1b140b
-- title:
--   In a finite projective group twirl, its squared Hilbert–Schmidt trace is
-- statement:
--   In a finite projective group twirl, its squared Hilbert–Schmidt trace is
--   the average overlap of the original matrix with its translates.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/Collision.lean#L51-L75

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

theorem Nonadditivity.Collision.twirl_square {G : Type*} [AddCommGroup G] [Fintype G]
    (U : G → unitary (Matrix d d ℂ))
    (hact : ∀ y z X, translate U y (translate U z X) = translate U (y+z) X)
    (X : Matrix d d ℂ) :
    let Y := (KrausChannel.uniformUnitary U).map X
    (Y*Y).trace = ((Fintype.card G : ℂ)⁻¹) * ∑ y, (X * translate U y X).trace := by sorry
