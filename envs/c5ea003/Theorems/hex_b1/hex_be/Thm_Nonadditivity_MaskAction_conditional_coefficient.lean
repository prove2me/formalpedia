-- Prove2me | Theorems.hex_b1.hex_be.Thm_Nonadditivity_MaskAction_conditional_coefficient
-- name    : Nonadditivity.MaskAction.conditional_coefficient
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:18:22.358534+00:00
-- url     : https://prove2.me/theorems/b1bead7c-5b74-55b9-b187-d6d97ec29679
-- title:
--   For any displacement representation with the Weyl conjugation law, the
-- statement:
--   For any displacement representation with the Weyl conjugation law, the
--   actual Kraus map multiplies the trace coefficients by the mask indicator.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/MaskAction.lean#L45-L70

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

theorem Nonadditivity.MaskAction.conditional_coefficient (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (W : (Fin m → ZMod p) → Matrix d d ℂ)
    (hconj : ∀ y v, (U y : Matrix d d ℂ)ᴴ * W v * (U y : Matrix d d ℂ) =
      ZMod.stdAddChar (∑ i, y i * v i) • W v)
    (b : Fin m → Bool) (X : Matrix d d ℂ) (v : Fin m → ZMod p) :
    ((conditionalChannel b U).map X * W v).trace =
      if ∀ i, v i ≠ 0 → b i = true then (X * W v).trace else 0 := by sorry
