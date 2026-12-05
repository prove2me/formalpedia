-- Prove2me | Theorems.hex_e8.hex_6a.Thm_Nonadditivity_ListRecovery_corrected_fraction
-- name    : Nonadditivity.ListRecovery.corrected_fraction
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:18:10.953774+00:00
-- url     : https://prove2.me/theorems/e86aa98a-b0e1-5c7a-a738-141fab6e554f
-- title:
--   Even after any deterministic Schur correction from the untouched
-- statement:
--   Even after any deterministic Schur correction from the untouched
--   entries, the rectangle of a uniform alternating form has exactly the uniform
--   law on linear maps. The quantifiers allow `C` to depend on the chosen core
--   minor and all entries crossing it.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/ListRecovery.lean#L237-L272

import Definitions.hex_17.hex_52.Def_CapacityGap_ListRecovery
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

/-! List recovery for the uniform linear rectangle appearing after Schur
complementation of an alternating form. All counts are finite. -/

open Nonadditivity
open Nonadditivity.ListRecovery

open Finset

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
variable [Fintype V]























open RandomForm
variable {I Q B : Type*} [LinearOrder I] [Fintype I] [Fintype Q] [DecidableEq Q]
  [Fintype B] [DecidableEq B]

omit [DecidableEq Q] in

theorem Nonadditivity.ListRecovery.corrected_fraction (row : Q ↪ I) (col : B ↪ I) (h : ∀ i j, row i ≠ col j)
    (C : ({e // e ∉ Set.range (rectangleEdges row col h)} → K) → Matrix Q B K)
    [Fintype ((B → K) →ₗ[K] (Q → K))] (E : Finset ((B → K) →ₗ[K] (Q → K)))
    [DecidableEq ((B → K) →ₗ[K] (Q → K))] :
    ((univ.filter (fun J => (correctedRectangle row col h C J).toLin' ∈ E)).card:ℝ) /
      Fintype.card (UpperPairs I → K) = (E.card:ℝ) / Fintype.card ((B → K) →ₗ[K] (Q → K)) := by sorry
