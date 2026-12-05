-- Prove2me | Theorems.hex_72.hex_30.Thm_Nonadditivity_ExteriorTwirl_conditional_map
-- name    : Nonadditivity.ExteriorTwirl.conditional_map
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:16:59.20726+00:00
-- url     : https://prove2.me/theorems/723090f8-b8e3-559b-b7d2-a12ac29cc80a
-- title:
--   Conditional map (Exterior Twirl)
-- statement:
--   After adjoining the fixed core, the conditional channel is the exterior-coordinate channel with the displacement vectors extended to the full coordinate space.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/ExteriorTwirl.lean#L42-L61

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

theorem Nonadditivity.ExteriorTwirl.conditional_map (S : Finset (Fin m)) (e : Fin r ≃ {i : Fin m // i ∉ S})
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) (b : Fin r → Bool) (X : Matrix d d ℂ) :
    (MaskAction.conditionalChannel (liftMask S e b) U).map X =
      (MaskAction.conditionalChannel b (fun x => U (extend S e x))).map X := by sorry
