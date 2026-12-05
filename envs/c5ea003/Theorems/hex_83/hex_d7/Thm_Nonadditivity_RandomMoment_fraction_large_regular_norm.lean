-- Prove2me | Theorems.hex_83.hex_d7.Thm_Nonadditivity_RandomMoment_fraction_large_regular_norm
-- name    : Nonadditivity.RandomMoment.fraction_large_regular_norm
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:22:33.821316+00:00
-- url     : https://prove2.me/theorems/83d7c926-5c02-5af2-8b84-76f41a9daa0d
-- title:
--   Finite-cardinality Markov estimate for the fraction of forms with a large
-- statement:
--   Finite-cardinality Markov estimate for the fraction of forms with a large
--   operator norm. The dimension cost `p^m` refers to the regular representation.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/RandomMoment.lean#L279-L311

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

theorem Nonadditivity.RandomMoment.fraction_large_regular_norm {p : ℕ} [Fact p.Prime] (m b : ℕ) (z T : ℝ)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hT : 0 < T) :
    (((Finset.univ.filter (fun J : Nonadditivity.RandomMoment.Form p m => T ≤ ‖radialOperator J z‖)).card : ℝ) /
      Fintype.card (Nonadditivity.RandomMoment.Form p m)) ≤
      (p : ℝ)^m * ((p : ℝ)^((2*b)*(2*b)) * (1 + ((p : ℝ)-1)*z^2)^(b*m)) / T^(2*b) := by sorry
