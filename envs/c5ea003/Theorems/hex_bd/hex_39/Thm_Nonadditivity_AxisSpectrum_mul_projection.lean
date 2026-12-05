-- Prove2me | Theorems.hex_bd.hex_39.Thm_Nonadditivity_AxisSpectrum_mul_projection
-- name    : Nonadditivity.AxisSpectrum.mul_projection
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:02:01.125913+00:00
-- url     : https://prove2.me/theorems/bd396a40-8d2d-5f4e-8b14-c9f957a3370c
-- title:
--   Different spectral blocks are orthogonal
-- statement:
--   Different spectral blocks are orthogonal.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/AxisSpectrum.lean#L51-L65

import Definitions.hex_8b.hex_9b.Def_CapacityGap_AxisSpectrum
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

/-! Spectral projections for a nonzero cyclic residual Weyl axis. -/

open Nonadditivity
open Nonadditivity.AxisSpectrum
open CoreTensor
open scoped Classical Matrix Kronecker ComplexOrder MatrixOrder
variable {p : ℕ} [Fact p.Prime] {V R : Type*} [AddCommGroup V] [Module (ZMod p) V]
  [DecidableEq V] [Fintype R] [DecidableEq R]
variable (B : LinearMap.BilinForm (ZMod p) V) (X : Representation B R) (ha : B.IsAlt) (v : V)
include ha

theorem Nonadditivity.AxisSpectrum.mul_projection (x y : ZMod p) :
    projection B X v x * projection B X v y = if x=y then projection B X v y else 0 := by sorry
