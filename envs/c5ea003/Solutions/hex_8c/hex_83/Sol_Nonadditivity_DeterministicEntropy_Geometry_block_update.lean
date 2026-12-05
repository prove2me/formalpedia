-- Prove2me | solution 1 for Nonadditivity.DeterministicEntropy.Geometry.block_update
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:22:47.250909+00:00
-- url     : https://prove2.me/submissions/55bee8c3-fd24-47a8-a472-484b64e4add9

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Definitions.hex_f5.hex_bf.Def_CapacityGap_DeterministicEntropyGeometry
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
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
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Trace
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Theorems.hex_7f.hex_6d.Thm_Nonadditivity_QueryMasks_update_of_projection

/-! Completed cores and Schur queries for a direct sum of different forms.
In the Fourier label, a row of block j reads only the word of block j. -/

open Nonadditivity
open Nonadditivity.DeterministicEntropy
open Nonadditivity.DeterministicEntropy.Geometry
open Finset BlockCoordinates BlockGeometry
open scoped Classical Matrix
variable {p n m : ℕ} [Fact p.Prime]
local notation "E" => Fin m → ZMod p
local notation "F" => Fin (n*m) → ZMod p

















open RandomForm SchurProjection ChartWords
open scoped Classical Matrix
section Schur
variable {S A : Fin n → Type*}
    [∀ i,Fintype (S i)] [∀ i,DecidableEq (S i)] [∀ i,Fintype (A i)] [∀ i,DecidableEq (A i)]
variable (J : Fin n → UpperPairs (Fin m) → ZMod p) (core : ∀ i,S i ↪ Fin m) (col : ∀ i,A i ↪ Fin m)
    (hd : ∀ i s a, core i s≠col i a)
    (hi : ∀ i, IsUnit ((ChartCore.matrix (J i)).submatrix (core i) (core i)).det)























end Schur

open ChartCore SchurProjection RandomForm
variable {S : Fin n → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]

theorem solution (J : Fin n → UpperPairs (Fin m) → ZMod p) (core : ∀ j,S j ↪ Fin m)
    (hi : ∀ j, IsUnit ((matrix (J j)).submatrix (core j) (core j)).det)
    (b : Fin (n*m) → Bool) (U : Submodule (ZMod p) ((manyForm (n:=n) J).orthogonal (coreSpace core)))
    (hb : DualMask.retained b=CoreMaskTwirl.total (manyForm (n:=n) J) (coreSpace core) U)
    (j : Fin n) (i : Fin m) : DualMask.retained (Function.update b (finProdFinEquiv (j,i)) true)=
      CoreMaskTwirl.total (manyForm (n:=n) J) (coreSpace core)
        (U ⊔ Submodule.span (ZMod p) {query J core hi j i}) := by
  apply QueryMasks.update_of_projection _ _ b U hb
  have h (a : Fin n) (l : Fin m) : blocks (p:=p) n m (Pi.single (finProdFinEquiv (j,i)) 1) a l =
      if a=j then (Pi.single i 1 : Fin m → ZMod p) l else 0 := by
    change (Pi.single (finProdFinEquiv (j,i)) 1 : Fin (n*m) → ZMod p) (finProdFinEquiv (a,l))=_
    by_cases e : a=j <;> by_cases f : l=i <;> simp [Pi.single_apply,e,f,Prod.ext_iff]
  apply (mem_lift _ _).mpr
  intro a
  by_cases e : a=j
  · subst a
    have he : blocks (p:=p) n m (Pi.single (finProdFinEquiv (j,i)) 1) j=Pi.single i 1 := by funext l; simp [h]
    change blocks n m (_-single j (projected (J j) (core j) i)) j ∈ _
    rw [map_sub,Pi.sub_apply,he]
    simp only [single,LinearEquiv.apply_symm_apply,Pi.single_eq_same,projected,sub_sub_cancel]
    exact Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨z,rfl⟩)
  · have he : blocks (p:=p) n m (Pi.single (finProdFinEquiv (j,i)) 1) a=0 := by funext l; simp [h,e]
    change blocks n m (_-single j (projected (J j) (core j) i)) a ∈ _
    rw [map_sub,Pi.sub_apply,he]
    simp [single,e]
