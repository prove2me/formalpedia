-- Prove2me | Definitions.hex_c5.hex_72.Def_CapacityGap_MaskWords
-- name    : CapacityGap_MaskWords
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:00:02.544916+00:00
-- url     : https://prove2.me/theorems/c572eac8-0653-5164-91db-98e50996edc0
-- title:
--   Retained coordinate masks are exactly a completed core plus the projected Schur words
-- statement:
--   Retained coordinate masks are exactly a completed core plus the projected Schur words.
--
--   The Fourier support as a submodule of the residual displacement space.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/MaskWords.lean

import Definitions.hex_54.hex_57.Def_CapacityGap_ChartWords
import Definitions.hex_2e.hex_5b.Def_CapacityGap_DualMask
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Retained coordinate masks are exactly a completed core plus the projected Schur words. -/
noncomputable section
namespace Nonadditivity.MaskWords
open Finset RandomForm SchurProjection ChartWords
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {I S A : Type*} [Fintype I] [LinearOrder I]
  [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
variable (J : UpperPairs I → ZMod p) (core : S ↪ I) (col : A ↪ I)
local notation "P" => coreSpan (K:=ZMod p) core









/-- The Fourier support as a submodule of the residual displacement space. -/
def support : Submodule (ZMod p) ((ChartCore.matrix J).toBilin'.orthogonal P) :=
  (LinearMap.range (encode J core col)).comap ((ChartCore.matrix J).toBilin'.orthogonal P).subtype





end Nonadditivity.MaskWords


