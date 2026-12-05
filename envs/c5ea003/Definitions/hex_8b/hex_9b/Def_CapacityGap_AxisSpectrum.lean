-- Prove2me | Definitions.hex_8b.hex_9b.Def_CapacityGap_AxisSpectrum
-- name    : CapacityGap_AxisSpectrum
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:59:20.311371+00:00
-- url     : https://prove2.me/theorems/8b9b9d8c-1cb7-56a1-b945-0500c69ac2b2
-- title:
--   Spectral projections for a nonzero cyclic residual Weyl axis
-- statement:
--   Spectral projections for a nonzero cyclic residual Weyl axis.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/AxisSpectrum.lean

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

/-! Spectral projections for a nonzero cyclic residual Weyl axis. -/
noncomputable section
namespace Nonadditivity.AxisSpectrum
open CoreTensor
open scoped Classical Matrix Kronecker ComplexOrder MatrixOrder
variable {p : ℕ} [Fact p.Prime] {V R : Type*} [AddCommGroup V] [Module (ZMod p) V]
  [DecidableEq V] [Fintype R] [DecidableEq R]
variable (B : LinearMap.BilinForm (ZMod p) V) (X : Representation B R) (ha : B.IsAlt) (v : V)

def coeff (x j : ZMod p) : ℂ := (p : ℂ)⁻¹ * ZMod.stdAddChar (-x*j)

def projection (x : ZMod p) : Matrix R R ℂ := ∑ j, coeff x j • X.W (j • v)





















end Nonadditivity.AxisSpectrum


