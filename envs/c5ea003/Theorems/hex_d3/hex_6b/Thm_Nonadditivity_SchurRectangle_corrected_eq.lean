-- Prove2me | Theorems.hex_d3.hex_6b.Thm_Nonadditivity_SchurRectangle_corrected_eq
-- name    : Nonadditivity.SchurRectangle.corrected_eq
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:26:57.718756+00:00
-- url     : https://prove2.me/theorems/d36b7af4-415e-53a6-87f4-c50535831f72
-- title:
--   The actual signed upper-coordinate Schur complement equals the tested
-- statement:
--   The actual signed upper-coordinate Schur complement equals the tested
--   corrected rectangle. Singular core minors are allowed by the matrix inverse
--   convention; the geometric application uses nonsingular ones.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SchurRectangle.lean#L41-L77

import Definitions.hex_5d.hex_ee.Def_CapacityGap_SchurRectangle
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
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-! An explicit principal Schur complement, indexed by independent upper entries. -/

open Nonadditivity
open Nonadditivity.SchurRectangle

open Finset ListRecovery RandomForm ChartCore

variable {K ι R A S : Type*} [Field K] [LinearOrder ι] [Fintype ι]
  [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]

omit [Fintype ι] [DecidableEq R] [DecidableEq A] in

theorem Nonadditivity.SchurRectangle.corrected_eq (row : R ↪ ι) (col : A ↪ ι) (core : S ↪ ι) (h : ∀ i j, row i ≠ col j)
    (hr : ∀ i j, core i ≠ row j) (hc : ∀ i j, core i ≠ col j) (J : UpperPairs ι → K) :
    correctedRectangle row col h (correction row col core h) J = schur row col core J := by sorry
