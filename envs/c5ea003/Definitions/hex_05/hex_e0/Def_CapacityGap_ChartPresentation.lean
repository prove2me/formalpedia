-- Prove2me | Definitions.hex_05.hex_e0.Def_CapacityGap_ChartPresentation
-- name    : CapacityGap_ChartPresentation
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:11:52.954935+00:00
-- url     : https://prove2.me/theorems/05e01127-8037-55bb-804b-4aff9e2983a1
-- title:
--   The finite physical chart in the index types of the strict-shortfall challenge
-- statement:
--   The finite physical chart in the index types of the strict-shortfall challenge.
--
--   Reindex both rows and columns of a unitary by the same equivalence.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/ChartPresentation.lean

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_44.hex_48.Def_CapacityGap_LocalChart
import Definitions.hex_0a.hex_2c.Def_Nonadditivity_ChannelReindex
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The finite physical chart in the index types of the strict-shortfall challenge. -/
noncomputable section
namespace Nonadditivity.ChartPresentation
open Entropy Channels LocalChart
open scoped Matrix Classical

/-- Reindex both rows and columns of a unitary by the same equivalence. -/
def relabel {d e : Type*} [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
    (u : d ≃ e) (A : unitary (Matrix d d ℂ)) : unitary (Matrix e e ℂ) :=
  ⟨Matrix.reindex u u (A : Matrix d d ℂ),by
    apply Unitary.mem_iff.mpr
    change ((A:Matrix d d ℂ).submatrix u.symm u.symm)ᴴ * (A:Matrix d d ℂ).submatrix u.symm u.symm = 1 ∧
      (A:Matrix d d ℂ).submatrix u.symm u.symm * ((A:Matrix d d ℂ).submatrix u.symm u.symm)ᴴ=1
    have a : (A:Matrix d d ℂ)ᴴ*A=1 := Unitary.coe_star_mul_self A
    have b : (A:Matrix d d ℂ)*(A:Matrix d d ℂ)ᴴ=1 := Unitary.coe_mul_star_self A
    simp only [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,a,b,Matrix.submatrix_one_equiv,and_self]⟩



def reshape (D : Type*) (n m : ℕ) : (Fin (n*m) → D) ≃ (Fin n → Fin m → D) where
  toFun x i j := x (finProdFinEquiv (i,j))
  invFun x i := x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  left_inv x := funext fun i => congrArg x (finProdFinEquiv.apply_symm_apply i)
  right_inv x := by ext i j; simp only [Equiv.symm_apply_apply]



variable {p g : ℕ} [Fact p.Prime] (A : Chart p g)
local notation "m" => (2*g^2)
local notation "V" => (Fin m → ZMod p)
local notation "D" => Fin (p^(m/2))


















end Nonadditivity.ChartPresentation
namespace Nonadditivity.ChartPresentation
open Entropy Channels LocalChart
open scoped Matrix Classical
variable {p g : ℕ} [Fact p.Prime] (A : Chart p g)



end Nonadditivity.ChartPresentation


