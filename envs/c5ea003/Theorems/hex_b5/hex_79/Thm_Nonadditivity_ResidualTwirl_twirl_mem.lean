-- Prove2me | Theorems.hex_b5.hex_79.Thm_Nonadditivity_ResidualTwirl_twirl_mem
-- name    : Nonadditivity.ResidualTwirl.twirl_mem
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:22:48.360777+00:00
-- url     : https://prove2.me/theorems/b5796bb2-de31-52ea-917d-e16fbf053abd
-- title:
--   The input to the supported square-root Fourier expansion is an actual
-- statement:
--   The input to the supported square-root Fourier expansion is an actual
--   uniform Weyl twirl of an arbitrary full-register matrix.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/ResidualTwirl.lean#L68-L85

import Definitions.hex_2c.hex_da.Def_CapacityGap_ResidualTwirl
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

open Nonadditivity
open Nonadditivity.ResidualTwirl
open Finset CoreTensor ChartFourier
open scoped Classical Matrix Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {p : ℕ} [Fact p.Prime] {V M R : Type*} [AddCommGroup V]
  [Module (ZMod p) V] [Fintype V] [DecidableEq V] [FiniteDimensional (ZMod p) V]
  [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R] [Nonempty R]
variable (B : LinearMap.BilinForm (ZMod p) V) (X : Representation B R)
    (U : Submodule (ZMod p) V)

theorem Nonadditivity.ResidualTwirl.twirl_mem (ha : B.IsAlt) (hn : B.Nondegenerate) (h₂ : (2:ZMod p)≠0)
    (hd : Fintype.card V=Fintype.card R*Fintype.card R) (b : Matrix (M×R) (M×R) ℂ) :
    twirl B X U b ∈ algebra B X U := by sorry
