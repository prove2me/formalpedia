-- Prove2me | solution 1 for Nonadditivity.MaskWords.split
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:19:51.500798+00:00
-- url     : https://prove2.me/submissions/c6ff2a7a-3234-48d4-b2ec-2f81421454ae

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

omit [Fintype I] in
private theorem correction (i : I) :
    (∑ s, coefficients J core s i • Pi.single (core s) 1) ∈ P :=
  Submodule.sum_mem _ (fun s _ => Submodule.smul_mem _ _ (basis_mem core s))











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

omit [Fintype I] in
theorem solution :
    P ⊔ LinearMap.range (encode J core col) = P ⊔ coreSpan col := by
  apply le_antisymm
  · refine sup_le le_sup_left ?_
    rintro _ ⟨x,rfl⟩
    apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem
    exact Submodule.sub_mem _ (le_sup_right (a:=P) (b:=coreSpan col) (basis_mem col j)) (le_sup_left (a:=P) (b:=coreSpan col) (correction J core (col j)))
  · refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
    rintro _ ⟨j,rfl⟩
    let c := ∑ s, coefficients J core s (col j) • Pi.single (core s) 1
    have hh : Pi.single (col j) (1:ZMod p)=c+projected J core (col j) := by
      unfold projected
      abel
    change Pi.single (col j) (1:ZMod p) ∈ P ⊔ LinearMap.range (encode J core col)
    rw [hh]
    apply Submodule.add_mem
    · exact le_sup_left (a:=P) (b:=LinearMap.range (encode J core col)) (correction J core (col j))
    · apply le_sup_right (a:=P) (b:=LinearMap.range (encode J core col))
      refine ⟨Pi.single j 1,?_⟩
      simp [encode,Pi.single_apply,ite_smul]
