-- Prove2me | Theorems.hex_6b.hex_0b.Thm_Nonadditivity_ChartCore_even_nullity
-- name    : Nonadditivity.ChartCore.even_nullity
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:02:49.191982+00:00
-- url     : https://prove2.me/theorems/6b0b988f-a44a-5b6e-bd51-2022ff97f711
-- title:
--   On an even-dimensional space over a field of odd characteristic, an
-- statement:
--   On an even-dimensional space over a field of odd characteristic, an
--   alternating form has even nullity.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/ChartCore.lean#L36-L65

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

theorem Nonadditivity.ChartCore.even_nullity {B : V →ₗ[K] V →ₗ[K] K} (hB : B.IsAlt)
    (h2 : (2:K) ≠ 0) (hV : Even (Module.finrank K V)) : Even (Module.finrank K (LinearMap.ker B)) := by sorry
