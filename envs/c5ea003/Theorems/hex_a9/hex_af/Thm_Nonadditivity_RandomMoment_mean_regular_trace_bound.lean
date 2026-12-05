-- Prove2me | Theorems.hex_a9.hex_af.Thm_Nonadditivity_RandomMoment_mean_regular_trace_bound
-- name    : Nonadditivity.RandomMoment.mean_regular_trace_bound
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:22:39.318834+00:00
-- url     : https://prove2.me/theorems/a9afc824-b5d4-5413-9aa0-15e22207207a
-- title:
--   The expected normalized trace of the even power in the twisted regular
-- statement:
--   The expected normalized trace of the even power in the twisted regular
--   representation, for a uniform alternating form over `𝔽_p`.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/RandomMoment.lean#L220-L242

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

theorem Nonadditivity.RandomMoment.mean_regular_trace_bound {p : ℕ} [Fact p.Prime] (m b : ℕ) (z : ℝ)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ((∑ J : UpperPairs (Fin m) → ZMod p,
      (radialOperator J z ^ (2*b)).trace / (Fintype.card (Fin m → ZMod p) : ℂ)) /
      (Fintype.card (UpperPairs (Fin m) → ZMod p) : ℂ)).re ≤
      (p : ℝ) ^ ((2*b)*(2*b)) * (1 + ((p : ℝ) - 1) * z^2) ^ (b*m) := by sorry
