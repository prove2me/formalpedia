-- Prove2me | Theorems.hex_5a.hex_d8.Thm_Nonadditivity_ChartFourier_characters
-- name    : Nonadditivity.ChartFourier.characters
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:10:27.8085+00:00
-- url     : https://prove2.me/theorems/5ad842ff-8f5f-5fb5-8439-b3db88b82185
-- title:
--   Exact orthogonality for the full residual Weyl characters, even if the
-- statement:
--   Exact orthogonality for the full residual Weyl characters, even if the
--   restriction to the retained labels is degenerate.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/ChartFourier.lean#L131-L156

import Definitions.hex_5f.hex_35.Def_CapacityGap_ChartFourier
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic

/-! Fourier expansion and the conjugation characters in the physical residual chart. -/

open Nonadditivity
open Nonadditivity.ChartFourier
open Finset
open scoped Classical Matrix Kronecker ComplexOrder Matrix.Norms.L2Operator MatrixOrder
variable {p : ℕ} [Fact p.Prime] {V M R : Type*} [AddCommGroup V]
  [Module (ZMod p) V] [Fintype V] [DecidableEq V]
  [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R]

variable (B : LinearMap.BilinForm (ZMod p) V) (X : CoreTensor.Representation B R)
    (U : Submodule (ZMod p) V)

theorem Nonadditivity.ChartFourier.characters (hn : B.Nondegenerate) (w t : V) :
    ∑ v, ZMod.stdAddChar (B v w) * star (ZMod.stdAddChar (B v t)) =
      if w=t then (Fintype.card V:ℂ) else 0 := by sorry
