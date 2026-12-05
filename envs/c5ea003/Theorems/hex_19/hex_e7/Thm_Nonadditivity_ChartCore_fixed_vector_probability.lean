-- Prove2me | Theorems.hex_19.hex_e7.Thm_Nonadditivity_ChartCore_fixed_vector_probability
-- name    : Nonadditivity.ChartCore.fixed_vector_probability
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:12:50.468769+00:00
-- url     : https://prove2.me/theorems/19e7f1a5-fa92-5389-b13c-c035015cb56b
-- title:
--   Each nonzero vector is in the radical of at most a `p^(1-m)` fraction
-- statement:
--   Each nonzero vector is in the radical of at most a `p^(1-m)` fraction
--   of the uniformly sampled alternating forms.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/ChartCore.lean#L111-L133

import Definitions.hex_19.hex_fb.Def_CapacityGap_ChartCore
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Sqrt
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-! Nonsingularity of a uniformly chosen alternating form in even dimension. -/

open Nonadditivity
open Nonadditivity.ChartCore

open Finset RandomForm
open scoped Matrix Classical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem Nonadditivity.ChartCore.fixed_vector_probability [Fintype K] [DecidableEq K] {m : ℕ}
    (x : Fin m → K) (hx : x ≠ 0) :
    ((univ.filter (fun J : UpperPairs (Fin m) → K =>
      x ∈ LinearMap.ker (matrix J).toBilin')).card : ℝ) /
      Fintype.card (UpperPairs (Fin m) → K) ≤ 1 / (Fintype.card K : ℝ)^(m-1) := by sorry
