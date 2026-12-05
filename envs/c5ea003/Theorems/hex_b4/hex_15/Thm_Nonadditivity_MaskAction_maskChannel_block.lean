-- Prove2me | Theorems.hex_b4.hex_15.Thm_Nonadditivity_MaskAction_maskChannel_block
-- name    : Nonadditivity.MaskAction.maskChannel_block
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:18:32.38555+00:00
-- url     : https://prove2.me/theorems/b4153fba-9dae-575b-a68a-33bac67fdf51
-- title:
--   The diagonal block for a reported mask equals its Bernoulli probability
-- statement:
--   The diagonal block for a reported mask equals its Bernoulli probability
--   times the output of the conditional Kraus channel.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/MaskAction.lean#L72-L99

import Definitions.hex_82.hex_43.Def_CapacityGap_MaskAction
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
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Fourier action of a uniform displacement on the coordinates omitted by a mask. -/

open Nonadditivity
open Nonadditivity.MaskAction
open scoped Matrix

variable {p m : ℕ} [NeZero p]





open Channels

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem Nonadditivity.MaskAction.maskChannel_block (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (b : Fin m → Bool) (X : Matrix d d ℂ) (i j : d) :
    ((Flagged.maskChannel r hr₀ hr₁ U).map X) (b,i) (b,j) =
      (Tilt.maskMass r b : ℂ) * ((conditionalChannel b U).map X) i j := by sorry
