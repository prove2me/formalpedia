-- Prove2me | Definitions.hex_2c.hex_da.Def_CapacityGap_ResidualTwirl
-- name    : CapacityGap_ResidualTwirl
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:59:20.818222+00:00
-- url     : https://prove2.me/theorems/2cdaa447-29c5-5da1-90b8-c8325e3f8e0a
-- title:
--   Full residual Weyl averaging projects a matrix onto the supported Fourier algebra
-- statement:
--   Full residual Weyl averaging projects a matrix onto the supported Fourier algebra.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/ResidualTwirl.lean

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

/-! Full residual Weyl averaging projects a matrix onto the supported Fourier algebra. -/
noncomputable section
namespace Nonadditivity.ResidualTwirl
open Finset CoreTensor ChartFourier
open scoped Classical Matrix Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {p : ℕ} [Fact p.Prime] {V M R : Type*} [AddCommGroup V]
  [Module (ZMod p) V] [Fintype V] [DecidableEq V] [FiniteDimensional (ZMod p) V]
  [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R] [Nonempty R]
variable (B : LinearMap.BilinForm (ZMod p) V) (X : Representation B R)
    (U : Submodule (ZMod p) V)

def twirl (b : Matrix (M×R) (M×R) ℂ) : Matrix (M×R) (M×R) ℂ :=
  (Fintype.card (B.orthogonal U):ℂ)⁻¹ • ∑ y : B.orthogonal U,
    ((1:Matrix M M ℂ) ⊗ₖ X.W y.val) * b * ((1:Matrix M M ℂ) ⊗ₖ X.W y.val)ᴴ













end Nonadditivity.ResidualTwirl


