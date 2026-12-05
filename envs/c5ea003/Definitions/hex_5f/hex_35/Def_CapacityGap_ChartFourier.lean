-- Prove2me | Definitions.hex_5f.hex_35.Def_CapacityGap_ChartFourier
-- name    : CapacityGap_ChartFourier
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:58:48.738993+00:00
-- url     : https://prove2.me/theorems/5f355cec-1125-599c-8002-e8543f3b74c2
-- title:
--   Fourier expansion and the conjugation characters in the physical residual chart
-- statement:
--   Fourier expansion and the conjugation characters in the physical residual chart.
--
--   Conjugation by the physical residual Weyl acts on each displacement coefficient by its symplectic character.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/ChartFourier.lean

import Definitions.hex_a4.hex_8d.Def_CapacityGap_CoreTensor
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
noncomputable section
namespace Nonadditivity.ChartFourier
open Finset
open scoped Classical Matrix Kronecker ComplexOrder Matrix.Norms.L2Operator MatrixOrder
variable {p : ℕ} [Fact p.Prime] {V M R : Type*} [AddCommGroup V]
  [Module (ZMod p) V] [Fintype V] [DecidableEq V]
  [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R]

variable (B : LinearMap.BilinForm (ZMod p) V) (X : CoreTensor.Representation B R)
    (U : Submodule (ZMod p) V)

def generators : Set (Matrix (M×R) (M×R) ℂ) :=
  {x | ∃ (u : U) (C : Matrix M M ℂ), x = C ⊗ₖ X.W u.val}

def algebra : StarSubalgebra ℂ (Matrix (M×R) (M×R) ℂ) :=
  StarAlgebra.adjoin ℂ (generators B X U)











omit [Fintype V] in
/-- Conjugation by the physical residual Weyl acts on each displacement
coefficient by its symplectic character. -/
theorem conjugate (ha : B.IsAlt) (h₂ : (2:ZMod p)≠0) (v w : V) :
    X.W v * X.W w * (X.W v)ᴴ = ZMod.stdAddChar (B v w) • X.W w := by
  rw [←X.adjoint,X.mul,smul_mul_assoc,X.mul,smul_smul,←AddChar.map_add_eq_mul]
  have hp : B v w / 2 + B (v+w) (-v) / 2 = B v w := by
    have hneg := (ha.neg_eq v w).symm
    simp [map_add,ha v,hneg]
    field_simp
    ring
  rw [hp]
  simp





end Nonadditivity.ChartFourier


