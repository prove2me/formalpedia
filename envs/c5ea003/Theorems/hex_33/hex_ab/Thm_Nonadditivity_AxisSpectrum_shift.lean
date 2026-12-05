-- Prove2me | Theorems.hex_33.hex_ab.Thm_Nonadditivity_AxisSpectrum_shift
-- name    : Nonadditivity.AxisSpectrum.shift
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:01:59.953625+00:00
-- url     : https://prove2.me/theorems/33ab4eda-8efd-5739-bc88-bf37e706b4eb
-- title:
--   Conjugation by a word displaces the cyclic eigenvalue by its measured symplectic pairing
-- statement:
--   Conjugation by a word displaces the cyclic eigenvalue by its measured symplectic pairing.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/AxisSpectrum.lean#L104-L121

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

theorem Nonadditivity.AxisSpectrum.shift [Fintype V] [Nonempty R] (h₂ : (2:ZMod p)≠0) (w : V) (x : ZMod p) :
    X.W w*projection B X v x = projection B X v (x+B v w)*X.W w := by sorry
