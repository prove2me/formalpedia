-- Prove2me | Definitions.hex_6e.hex_d0.Def_CapacityGap_BlockAveraging
-- name    : CapacityGap_BlockAveraging
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:11:07.248044+00:00
-- url     : https://prove2.me/theorems/6ed0dd34-7f7f-59bd-b573-0d5bd459dfe6
-- title:
--   Each channel use has its original one-block mask law inside arbitrarily
-- statement:
--   Each channel use has its original one-block mask law inside arbitrarily
--   many uses. This computes the expected fraction of exceptional blocks.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/BlockAveraging.lean

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Definitions.hex_e9.hex_67.Def_CapacityGap_RegularMasks
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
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
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Each channel use has its original one-block mask law inside arbitrarily
many uses. This computes the expected fraction of exceptional blocks. -/
noncomputable section
namespace Nonadditivity.BlockAveraging
open Finset MaskDerivative RegularMasks
variable {n m : ℕ}

def rows {A : Type*} (n m : ℕ) : (Fin (n*m) → A) ≃ (Fin n → Fin m → A) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl A)).trans (Equiv.curry (Fin n) (Fin m) A)



theorem product_rows (v : ℝ) (b : Fin (n*m) → Bool) :
    (∏ i,bit v (b i)) = ∏ j,∏ i,bit v (rows n m b j i) := by
  calc
    _ = ∏ x : Fin n × Fin m, bit v (b (finProdFinEquiv x)) := (finProdFinEquiv.prod_comp _).symm
    _ = _ := Fintype.prod_prod_type _

theorem one_factor {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (j : I) (w : A → ℝ) (hw : ∑ a,w a=1) (f : A → ℝ) :
    (∑ x : I → A,(∏ i,w (x i))*f (x j)) = ∑ a,w a*f a := by
  let g (i : I) (a : A) := w a*(if i=j then f a else 1)
  have eq (x : I → A) : (∏ i,w (x i))*f (x j) = ∏ i,g i (x i) := by
    simp only [g,Finset.prod_mul_distrib]
    simp
  simp_rw [eq]
  rw [← Fintype.prod_sum]
  have other (i : I) (h : i≠j) : ∑ a,g i a = 1 := by simp [g,h,hw]
  rw [Finset.prod_eq_single j (fun i _ h => other i h) (by simp)]
  simp [g]

theorem marginal (f : (Fin m → Bool) → ℝ) (j : Fin n) (v : ℝ) :
    mean (fun b => f (rows n m b j)) v=mean f v := by
  change (∑ b,(∏ i,bit v (b i))*f (rows n m b j))=_
  simp_rw [product_rows (n:=n) (m:=m)]
  let w (a : Fin m → Bool) := ∏ i,bit v (a i)
  change (∑ b,(∏ i,w (rows n m b i))*f (rows n m b j))=_
  rw [(rows n m).sum_comp (fun x => (∏ i,w (x i))*f (x j))]
  exact one_factor j w (MaskCounts.normalized v) f





end Nonadditivity.BlockAveraging


