-- Prove2me | Theorems.hex_f5.hex_e2.Thm_Nonadditivity_PrincipalMinor_pivot_fraction
-- name    : Nonadditivity.PrincipalMinor.pivot_fraction
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:21:50.702579+00:00
-- url     : https://prove2.me/theorems/f5e2584a-8b16-57eb-a0d7-86a6119b09a2
-- title:
--   Counting completions gives a uniform bound for each prescribed pair
-- statement:
--   Counting completions gives a uniform bound for each prescribed pair
--   of pivot sets, without counting subspaces over the ground field.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/PrincipalMinor.lean#L122-L151

import Definitions.hex_5a.hex_e9.Def_CapacityGap_PrincipalMinor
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
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-! Uniform bounds on the nullities of all coordinate restrictions.
A pair of disjoint information sets within a single radical forces a unique
completion of their rectangular cross-block after the other entries are fixed. -/

open Nonadditivity
open Nonadditivity.PrincipalMinor

open Finset RandomForm ListRecovery ChartCore
open scoped Classical
variable {K ι : Type*} [Field K] [Fintype ι] [LinearOrder ι]

theorem Nonadditivity.PrincipalMinor.pivot_fraction [Fintype K] {s : Finset ι} {a b : Finset s} (hab : Disjoint a b)
    (h₂ : (2:K) ≠ 0) :
    ((univ.filter (fun J : UpperPairs ι → K => HasPivots J s a b)).card : ℝ) /
      Fintype.card (UpperPairs ι → K) ≤ 1/(Fintype.card K : ℝ)^(a.card*b.card) := by sorry
