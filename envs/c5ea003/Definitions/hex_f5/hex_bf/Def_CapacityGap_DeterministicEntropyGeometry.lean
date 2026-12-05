-- Prove2me | Definitions.hex_f5.hex_bf.Def_CapacityGap_DeterministicEntropyGeometry
-- name    : CapacityGap_DeterministicEntropyGeometry
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:10:54.140759+00:00
-- url     : https://prove2.me/theorems/f5bf95ea-3a5f-53dc-b3e3-c8ce0a144edd
-- title:
--   Completed cores and Schur queries for a direct sum of different forms
-- statement:
--   Completed cores and Schur queries for a direct sum of different forms.
--   In the Fourier label, a row of block j reads only the word of block j.
--
--   One Fourier word is a tuple of individual block words.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/DeterministicEntropyGeometry.lean

import Definitions.hex_56.hex_82.Def_CapacityGap_BlockGeometry
import Definitions.hex_ef.hex_cf.Def_CapacityGap_ResidualWords
import Definitions.hex_8e.hex_ba.Def_CapacityGap_CoreMaskTwirl
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Definitions.hex_12.hex_d9.Def_CapacityGap_ChartTransport
import Definitions.hex_c1.hex_4a.Def_CapacityGap_PhysicalSprinkling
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

namespace Nonadditivity.BlockCompletion
end Nonadditivity.BlockCompletion

namespace Nonadditivity.QueryMasks
end Nonadditivity.QueryMasks

/-! Completed cores and Schur queries for a direct sum of different forms.
In the Fourier label, a row of block j reads only the word of block j. -/
noncomputable section
namespace Nonadditivity.DeterministicEntropy.Geometry
open Finset BlockCoordinates BlockGeometry
open scoped Classical Matrix
variable {p n m : ℕ} [Fact p.Prime]
local notation "E" => Fin m → ZMod p
local notation "F" => Fin (n*m) → ZMod p

def form (B : Fin n → LinearMap.BilinForm (ZMod p) E) : LinearMap.BilinForm (ZMod p) F :=
  ∑ i, (B i).compl₁₂ ((LinearMap.proj i).comp (blocks n m).toLinearMap)
    ((LinearMap.proj i).comp (blocks n m).toLinearMap)

theorem form_apply (B : Fin n → LinearMap.BilinForm (ZMod p) E) (x y : F) :
    form B x y = ∑ j, B j (blocks n m x j) (blocks n m y j) := by
  simp [form, LinearMap.sum_apply]

theorem pair_left (B : Fin n → LinearMap.BilinForm (ZMod p) E) (j : Fin n) (x : E) (v : F) :
    form B (single j x) v = B j x (blocks n m v j) := by
  simp [form_apply,single,Pi.single_apply,apply_ite,ite_apply]

theorem pair_right (B : Fin n → LinearMap.BilinForm (ZMod p) E) (j : Fin n) (x : E) (v : F) :
    form B v (single j x) = B j (blocks n m v j) x := by
  simp [form_apply,single,Pi.single_apply,apply_ite]

theorem alt (B : Fin n → LinearMap.BilinForm (ZMod p) E) (ha : ∀ j, (B j).IsAlt) :
    (form B).IsAlt := fun x => by
  rw [form_apply]
  exact sum_eq_zero fun j _ => ha j (blocks n m x j)

theorem nondegenerate (B : Fin n → LinearMap.BilinForm (ZMod p) E) (ha : ∀ j, (B j).IsAlt)
    (hn : ∀ j, (B j).Nondegenerate) : (form B).Nondegenerate := by
  apply (alt B ha).isRefl.nondegenerate_iff_separatingLeft.mpr
  intro x hx
  apply (blocks (p:=p) n m).injective
  rw [map_zero]
  funext j
  apply (hn j).1
  intro y
  rw [← pair_right]
  exact hx _

theorem orthogonal (B : Fin n → LinearMap.BilinForm (ZMod p) E) (S : Fin n → Submodule (ZMod p) E) :
    (form B).orthogonal (lift S) = lift (fun j => (B j).orthogonal (S j)) := by
  ext x
  rw [mem_lift]
  constructor
  · intro h i y hy
    exact (pair_left B i y x).symm.trans (h _ (single_mem S i hy))
  · intro h y hy
    change form B y x=0
    rw [form_apply]
    exact sum_eq_zero (fun i _ => h i _ ((mem_lift S y).mp hy i))



open RandomForm SchurProjection ChartWords
open scoped Classical Matrix
section Schur
variable {S A : Fin n → Type*}
    [∀ i,Fintype (S i)] [∀ i,DecidableEq (S i)] [∀ i,Fintype (A i)] [∀ i,DecidableEq (A i)]
variable (J : Fin n → UpperPairs (Fin m) → ZMod p) (core : ∀ i,S i ↪ Fin m) (col : ∀ i,A i ↪ Fin m)
    (hd : ∀ i s a, core i s≠col i a)
    (hi : ∀ i, IsUnit ((ChartCore.matrix (J i)).submatrix (core i) (core i)).det)

abbrev oneForm (j : Fin n) := (ChartCore.matrix (J j)).toBilin'
abbrev manyForm : LinearMap.BilinForm (ZMod p) (Fin (n*m) → ZMod p) := form (oneForm J)
abbrev coreSpace := lift (fun i => coreSpan (K:=ZMod p) (core i))
abbrev rangeSpace := lift (fun i => LinearMap.range (encode (J i) (core i) (col i)))

include hi in
omit [∀ i, DecidableEq (A i)] in
theorem range_le : rangeSpace J core col ≤ (manyForm (n:=n) J).orthogonal (coreSpace core) := by
  rw [show (manyForm (n:=n) J).orthogonal (coreSpace core)=_ from orthogonal (oneForm J) _]
  intro x hx
  exact (mem_lift _ _).mpr (fun i => residual_support (J i) (core i) (col i) (hi i) ((mem_lift _ _).mp hx i))

def support := (rangeSpace J core col).comap ((manyForm (n:=n) J).orthogonal (coreSpace core)).subtype



/-- One Fourier word is a tuple of individual block words. -/
def words : (∀ i,A i → ZMod p) ≃ₗ[ZMod p] support J core col := by
  let v (x : ∀ i,A i → ZMod p) := (blocks (p:=p) n m).symm (fun i => encode (J i) (core i) (col i) (x i))
  have hv (x) : v x ∈ rangeSpace J core col :=
    (mem_lift _ _).mpr (by intro i; simp only [v,LinearEquiv.apply_symm_apply]; exact ⟨x i,rfl⟩)
  let W : (∀ i,A i → ZMod p) →ₗ[ZMod p] support J core col :=
    { toFun := fun x => ⟨⟨v x,range_le J core col hi (hv x)⟩,hv x⟩
      map_add' := by
        intro x y
        apply Subtype.ext; apply Subtype.ext; apply (blocks (p:=p) n m).injective
        change blocks n m (v (x+y))=blocks n m (v x+v y)
        simp only [v,map_add,LinearEquiv.apply_symm_apply]
        exact funext (fun i => map_add (encode (J i) (core i) (col i)) (x i) (y i))
      map_smul' := by
        intro a x
        apply Subtype.ext; apply Subtype.ext; apply (blocks (p:=p) n m).injective
        change blocks n m (v (a • x))=blocks n m (a • v x)
        simp only [v,map_smul,LinearEquiv.apply_symm_apply]
        exact funext (fun i => map_smul (encode (J i) (core i) (col i)) a (x i)) }
  apply LinearEquiv.ofBijective W
  constructor
  · intro x y h
    have hh := congrArg (fun z : support J core col => blocks n m z.val.val) h
    change blocks n m (v x)=blocks n m (v y) at hh
    simp only [v,LinearEquiv.apply_symm_apply] at hh
    exact funext fun i => injective (J i) (core i) (col i) (hd i) (congrFun hh i)
  · intro z
    have h := (mem_lift _ _).mp z.property
    choose x hx using h
    refine ⟨x,Subtype.ext (Subtype.ext ?_)⟩
    change v x=z.val.val
    apply (blocks (p:=p) n m).symm_apply_eq.mpr
    exact funext hx

def query (j : Fin n) (i : Fin m) : (manyForm (n:=n) J).orthogonal (coreSpace core) :=
  ⟨single j (projected (J j) (core j) i),by
    rw [show (manyForm (n:=n) J).orthogonal (coreSpace core)=_ from orthogonal (oneForm J) _]
    exact single_mem _ j (projected_mem (J j) (core j) (hi j) i)⟩








end Schur

open ChartCore SchurProjection RandomForm
variable {S : Fin n → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]




end Nonadditivity.DeterministicEntropy.Geometry


