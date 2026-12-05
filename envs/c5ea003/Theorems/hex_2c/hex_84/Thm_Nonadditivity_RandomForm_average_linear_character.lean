-- Prove2me | Theorems.hex_2c.hex_84.Thm_Nonadditivity_RandomForm_average_linear_character
-- name    : Nonadditivity.RandomForm.average_linear_character
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:22:17.161291+00:00
-- url     : https://prove2.me/theorems/2c84f0a3-7a2a-547b-a092-15f2a3fe004e
-- title:
--   Independence and additive-character orthogonality for a finite array of
-- statement:
--   Independence and additive-character orthogonality for a finite array of
--   uniform `ZMod p` entries. The character is the standard complex exponential.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/RandomForm.lean#L50-L66

import Definitions.hex_48.hex_ff.Def_CapacityGap_RandomForm
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

/-! # Uniform alternating forms and the Weyl phase of a word

An alternating form is sampled by independently choosing each strictly upper
triangular entry in `ZMod p`. The average phase of a fixed word is exactly the
indicator that every pair of its rows has vanishing signed pairing.
-/


open Nonadditivity
open Nonadditivity.RandomForm
open scoped BigOperators

variable {ι τ : Type*} [Fintype ι] [LinearOrder ι] [Fintype τ] [LinearOrder τ]

theorem Nonadditivity.RandomForm.average_linear_character {p : ℕ} [NeZero p] (I : Type*) [Fintype I] [DecidableEq I]
    (c : I → ZMod p) :
    (∑ J : I → ZMod p, ZMod.stdAddChar (∑ i, J i * c i)) / (Fintype.card (I → ZMod p) : ℂ) =
      if ∀ i, c i = 0 then 1 else 0 := by sorry
