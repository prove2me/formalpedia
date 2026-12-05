-- Prove2me | Theorems.hex_6b.hex_c5.Thm_Nonadditivity_ChartFourier_sqrt_expansion
-- name    : Nonadditivity.ChartFourier.sqrt_expansion
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:10:27.605377+00:00
-- url     : https://prove2.me/theorems/6bc5014d-a775-5687-a0b9-c0fcb5d51172
-- title:
--   The square root of a positive density in the mask algebra has a
-- statement:
--   The square root of a positive density in the mask algebra has a
--   Fourier expansion supported on the actual residual displacement subspace.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/ChartFourier.lean#L87-L106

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

theorem Nonadditivity.ChartFourier.sqrt_expansion [Nonempty R] {b : Matrix (M×R) (M×R) ℂ}
    (hb : b.PosSemidef) (hU : b ∈ algebra B X U) :
    ∃ C : U → Matrix M M ℂ, CFC.sqrt b =
      ∑ u, ((Real.sqrt (Fintype.card R):ℂ)⁻¹) • (C u ⊗ₖ X.W u.val) := by sorry
