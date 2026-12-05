-- Prove2me | Theorems.hex_b9.hex_3b.Thm_Nonadditivity_PrincipalMinor_unique_completion
-- name    : Nonadditivity.PrincipalMinor.unique_completion
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:21:57.945521+00:00
-- url     : https://prove2.me/theorems/b93b3110-2140-5f32-b775-0ed089875259
-- title:
--   Two alternating forms with the same complementary entries and a full
-- statement:
--   Two alternating forms with the same complementary entries and a full
--   radical projection on the same disjoint sets must coincide.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/PrincipalMinor.lean#L51-L120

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

theorem Nonadditivity.PrincipalMinor.unique_completion {s : Finset ι} {a b : Finset s} (hab : Disjoint a b)
    {J H : UpperPairs ι → K} (h₂ : (2:K) ≠ 0)
    (hJ : HasPivots J s a b) (hH : HasPivots H s a b)
    (hfree : ∀ e ∉ Set.range (rectangleEdges (Nonadditivity.PrincipalMinor.coord a) (Nonadditivity.PrincipalMinor.coord b) (Nonadditivity.PrincipalMinor.apart hab)), J e = H e) :
    J = H := by sorry
