-- Prove2me | Theorems.hex_27.hex_f2.Thm_Nonadditivity_PrincipalMinor_pivots_of_large_rad
-- name    : Nonadditivity.PrincipalMinor.pivots_of_large_rad
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:21:50.960953+00:00
-- url     : https://prove2.me/theorems/27f2aae9-f42a-59ad-bede-fb51da73d37d
-- title:
--   A radical of dimension at least twice k has two disjoint sets of k
-- statement:
--   A radical of dimension at least twice k has two disjoint sets of k
--   coordinates on which it can simultaneously interpolate arbitrary values.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/PrincipalMinor.lean#L153-L175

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

omit [Fintype ι] in

theorem Nonadditivity.PrincipalMinor.pivots_of_large_rad (J : UpperPairs ι → K) (s : Finset ι) (k : ℕ)
    (h : 2*k ≤ Module.finrank K (restrictedRad J s)) :
    ∃ a b : Finset s, Disjoint a b ∧ a.card=k ∧ b.card=k ∧ HasPivots J s a b := by sorry
