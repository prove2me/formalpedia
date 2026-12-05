-- Prove2me | solution 1 for Nonadditivity.MaskWords.retained_split
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:19:52.842473+00:00
-- url     : https://prove2.me/submissions/7a549bfd-2366-4e29-badb-18889222835f

import Definitions.hex_c5.hex_72.Def_CapacityGap_MaskWords
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Retained coordinate masks are exactly a completed core plus the projected Schur words. -/
noncomputable section
namespace Nonadditivity.MaskWords
open Finset RandomForm SchurProjection ChartWords
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {I S A : Type*} [Fintype I] [LinearOrder I]
  [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
variable (J : UpperPairs I → ZMod p) (core : S ↪ I) (col : A ↪ I)
local notation "P" => coreSpan (K:=ZMod p) core

omit [Fintype I] in
private theorem basis_mem {T : Type*} [Fintype T] [DecidableEq T] (j : T ↪ I) (t : T) :
    Pi.single (j t) (1:ZMod p) ∈ coreSpan j := Submodule.subset_span ⟨t,rfl⟩













end Nonadditivity.MaskWords

end

/-! Retained coordinate masks are exactly a completed core plus the projected Schur words. -/

open Nonadditivity
open Nonadditivity.MaskWords
open Finset RandomForm SchurProjection ChartWords
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {I S A : Type*} [Fintype I] [LinearOrder I]
  [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
variable (J : UpperPairs I → ZMod p) (core : S ↪ I) (col : A ↪ I)
local notation "P" => coreSpan (K:=ZMod p) core

theorem solution (mask : I → Bool) (hm : ∀ i, mask i=true ↔ i∈Set.range core ∨ i∈Set.range col) :
    DualMask.retained (p:=p) mask=P ⊔ coreSpan col := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    rw [Pi.basisFun_apply]
    rcases (hm i).mp (mem_filter.mp hi).2 with ⟨s,rfl⟩|⟨a,rfl⟩
    · exact le_sup_left (a:=P) (b:=coreSpan col) (basis_mem core s)
    · exact le_sup_right (a:=P) (b:=coreSpan col) (basis_mem col a)
  · apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨s,rfl⟩
      exact Submodule.subset_span ⟨core s,mem_filter.mpr ⟨mem_univ _,(hm _).mpr (.inl ⟨s,rfl⟩)⟩,Pi.basisFun_apply ..⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨a,rfl⟩
      exact Submodule.subset_span ⟨col a,mem_filter.mpr ⟨mem_univ _,(hm _).mpr (.inr ⟨a,rfl⟩)⟩,Pi.basisFun_apply ..⟩
