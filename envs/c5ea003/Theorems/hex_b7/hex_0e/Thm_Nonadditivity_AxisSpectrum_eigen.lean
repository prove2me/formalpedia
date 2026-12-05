-- Prove2me | Theorems.hex_b7.hex_0e.Thm_Nonadditivity_AxisSpectrum_eigen
-- name    : Nonadditivity.AxisSpectrum.eigen
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:01:40.17086+00:00
-- url     : https://prove2.me/theorems/b70e1fa2-36b3-5df9-8e21-0be34ddde6e8
-- title:
--   Each Fourier projection for a Weyl direction is an eigenprojection for every multiple of that direction
-- statement:
--   Each Fourier projection for a Weyl direction is an eigenprojection for every multiple of that direction. Its eigenvalue is the corresponding additive character.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/AxisSpectrum.lean#L34-L49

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

theorem Nonadditivity.AxisSpectrum.eigen (j x : ZMod p) :
    X.W (j • v)*projection B X v x = ZMod.stdAddChar (x*j) • projection B X v x := by sorry
