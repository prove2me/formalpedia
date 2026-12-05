-- Prove2me | Theorems.hex_5e.hex_e0.Thm_Nonadditivity_ExteriorTwirl_uniform_pullback
-- name    : Nonadditivity.ExteriorTwirl.uniform_pullback
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:16:58.546784+00:00
-- url     : https://prove2.me/theorems/5ee05267-4b02-54a7-b986-157bbee9311d
-- title:
--   Uniform pullback (Exterior Twirl)
-- statement:
--   A uniform random-unitary average is unchanged by parametrizing its index by a product with an extra uniformly sampled coordinate on which the unitary does not depend.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/ExteriorTwirl.lean#L23-L40

import Definitions.hex_41.hex_b4.Def_CapacityGap_ExteriorTwirl
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact reduction of all masked Kraus maps to the exterior coordinates of
a fixed core, including the empty exterior. The input matrix is unrestricted. -/

open Nonadditivity
open Nonadditivity.ExteriorTwirl
open Channels
open scoped Matrix
variable {m r p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]

theorem Nonadditivity.ExteriorTwirl.uniform_pullback {G K T : Type*} [Fintype G] [Fintype K] [Fintype T]
    [Nonempty G] [Nonempty K] [Nonempty T] (e : G ≃ K × T)
    (u : T → unitary (Matrix d d ℂ)) (X : Matrix d d ℂ) :
    (KrausChannel.uniformUnitary (fun g => u (e g).2)).map X =
      (KrausChannel.uniformUnitary u).map X := by sorry
