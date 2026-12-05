-- Prove2me | Theorems.hex_55.hex_41.Thm_Nonadditivity_RandomMoment_fraction_large_regular_norm_grid
-- name    : Nonadditivity.RandomMoment.fraction_large_regular_norm_grid
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:22:33.066724+00:00
-- url     : https://prove2.me/theorems/554139e2-9434-565b-84c8-378b9bd6d432
-- title:
--   A single alternating form controls the operator norms at every parameter in
-- statement:
--   A single alternating form controls the operator norms at every parameter in
--   an arbitrary finite grid, except for the stated fraction of forms.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/RandomMoment.lean#L313-L351

import Definitions.hex_1b.hex_12.Def_CapacityGap_RandomMoment
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Moments of the finite twisted regular representation

The matrix of a shift by `v` carries phase `e_p(J(v,b))` on basis vector `b`.
Its multiplication law gives the ordered phase used in the averaged word count.
-/


open Nonadditivity
open Nonadditivity.RandomMoment
open RandomForm
open scoped BigOperators
variable {p m : ℕ}










variable [NeZero p]

















section Representation
variable {d : Type*} [Fintype d] [DecidableEq d]









end Representation



















open scoped Matrix.Norms.L2Operator

theorem Nonadditivity.RandomMoment.fraction_large_regular_norm_grid {p : ℕ} [Fact p.Prime] (d b : ℕ)
    (Z : Finset ℝ) (hZ : ∀ z ∈ Z, 0 ≤ z ∧ z ≤ 1) (R : ℝ) (hR : 0 < R) :
    (((Finset.univ.filter (fun J : Nonadditivity.RandomMoment.Form p (2*d) => ∃ z ∈ Z,
      R * (1 + ((p : ℝ)-1)*z^2)^d ≤ ‖radialOperator J z‖)).card : ℝ) /
      Fintype.card (Nonadditivity.RandomMoment.Form p (2*d))) ≤
      Z.card * ((p : ℝ)^(2*d + (2*b)*(2*b)) / R^(2*b)) := by sorry
