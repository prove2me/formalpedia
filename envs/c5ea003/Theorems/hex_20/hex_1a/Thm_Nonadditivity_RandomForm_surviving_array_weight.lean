-- Prove2me | Theorems.hex_20.hex_1a.Thm_Nonadditivity_RandomForm_surviving_array_weight
-- name    : Nonadditivity.RandomForm.surviving_array_weight
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:22:25.642138+00:00
-- url     : https://prove2.me/theorems/201a8672-78f1-5c9c-af08-75b56e0d0887
-- title:
--   Weighted number of closed row arrays whose pairwise word phases vanish
-- statement:
--   Weighted number of closed row arrays whose pairwise word phases vanish.
--   The exponent `4*b^2` in the subspace count is written as `(2*b)*(2*b)`.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/RandomForm.lean#L127-L182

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

theorem Nonadditivity.RandomForm.surviving_array_weight {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (m b : ℕ) (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    (∑ X : Fin m → Fin (2*b) → K,
      if (∀ i, ∑ s, X i s = 0) ∧ (∀ i j, (∑ s, ∑ t,
        if s < t then X i s * X j t - X i t * X j s else 0) = 0) then
        ∏ i, z ^ (Finset.univ.filter (fun s => X i s ≠ 0)).card else 0) ≤
        (Fintype.card K : ℝ) ^ ((2*b)*(2*b)) * (1 + ((Fintype.card K : ℝ) - 1) * z^2) ^ (b*m) := by sorry
