-- Prove2me | Theorems.hex_d8.hex_ed.Thm_Nonadditivity_PrincipalMinor_simultaneous_nullity
-- name    : Nonadditivity.PrincipalMinor.simultaneous_nullity
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:21:57.245788+00:00
-- url     : https://prove2.me/theorems/d8ed6a02-fb10-5627-baa0-b9443133b217
-- title:
--   One exceptional event works for every mask of the sampled form
-- statement:
--   One exceptional event works for every mask of the sampled form.
--   The bound counts masks and pairs of pivot sets with a coarse factor 8^m.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/PrincipalMinor.lean#L188-L237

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

theorem Nonadditivity.PrincipalMinor.simultaneous_nullity [Fintype K] (k : ℕ) (h₂ : (2:K) ≠ 0) :
    ∃ G : Finset (UpperPairs ι → K),
      (Gᶜ.card : ℝ) / Fintype.card (UpperPairs ι → K) ≤
        (8:ℝ)^(Fintype.card ι)/(Fintype.card K : ℝ)^(k*k) ∧
      ∀ J ∈ G, ∀ s : Finset ι, Module.finrank K (restrictedRad J s) < 2*k := by sorry
