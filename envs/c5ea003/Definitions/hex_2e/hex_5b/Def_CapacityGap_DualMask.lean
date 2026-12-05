-- Prove2me | Definitions.hex_2e.hex_5b.Def_CapacityGap_DualMask
-- name    : CapacityGap_DualMask
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:59:27.154678+00:00
-- url     : https://prove2.me/theorems/2e5bfab0-bef8-5c57-af6b-e9c1e475f1b0
-- title:
--   Physical displacement coordinates for the masked channel, with its Heisenberg sign
-- statement:
--   Physical displacement coordinates for the masked channel, with its Heisenberg sign.
--
--   Convert a coordinate character to its symplectic representing vector. The negative sign gives the positive coordinate character in U* W(v) U. Retained coordinate labels span the reported mask.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/DualMask.lean

import Definitions.hex_5f.hex_35.Def_CapacityGap_ChartFourier
import Definitions.hex_82.hex_43.Def_CapacityGap_MaskAction
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Projection
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Physical displacement coordinates for the masked channel, with its Heisenberg sign. -/
noncomputable section
namespace Nonadditivity.DualMask
open Finset CoreTensor Channels
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {I d : Type*} [Fintype I] [DecidableEq I] [Fintype d] [DecidableEq d] [Nonempty d]
local notation "E" => I → ZMod p

/-- Convert a coordinate character to its symplectic representing vector. -/
def dual (B : LinearMap.BilinForm (ZMod p) E) (hn : B.Nondegenerate) : E ≃ₗ[ZMod p] E :=
  (dotProductEquiv (ZMod p) I).trans (B.toDual hn).symm

theorem pairing (B : LinearMap.BilinForm (ZMod p) E) (hn : B.Nondegenerate) (y v : E) :
    B (dual B hn y) v = ∑ i, y i * v i := by
  exact LinearMap.congr_fun ((B.toDual hn).apply_symm_apply ((dotProductEquiv (ZMod p) I) y)) v

/-- The negative sign gives the positive coordinate character in U* W(v) U. -/
def displacement (B : LinearMap.BilinForm (ZMod p) E) (ha : B.IsAlt) (hn : B.Nondegenerate)
    (X : Representation B d) (y : E) : unitary (Matrix d d ℂ) :=
  ⟨X.W (-dual B hn y), WeylBasis.unitary B X.W ha X.mul X.adjoint X.zero _⟩

omit [Nonempty d] in
theorem conjugation (B : LinearMap.BilinForm (ZMod p) E) (ha : B.IsAlt) (hn : B.Nondegenerate)
    (h₂ : (2:ZMod p)≠0) (X : Representation B d) (y v : E) :
    (displacement B ha hn X y : Matrix d d ℂ)ᴴ * X.W v * (displacement B ha hn X y : Matrix d d ℂ) =
      ZMod.stdAddChar (∑ i, y i * v i) • X.W v := by
  change (X.W (-dual B hn y))ᴴ * X.W v * X.W (-dual B hn y) = _
  simpa only [X.adjoint,Matrix.conjTranspose_conjTranspose,pairing B hn] using
    ChartFourier.conjugate B X ha h₂ (dual B hn y) v

/-- Retained coordinate labels span the reported mask. -/
def retained (mask : I → Bool) : Submodule (ZMod p) E :=
  CoreCompletion.maskSpan (Pi.basisFun (ZMod p) I) (univ.filter fun i => mask i=true)

/-- The dual displacements supported on erased coordinates are exactly the
annihilator of the retained Weyl-label subspace. -/
theorem annihilator (B : LinearMap.BilinForm (ZMod p) E) (ha : B.IsAlt) (hn : B.Nondegenerate)
    (mask : I → Bool) (y : E) :
    -dual B hn y ∈ B.orthogonal (retained mask) ↔ ∀ i, mask i=true → y i=0 := by
  have pa (i : I) : B ((Pi.basisFun (ZMod p) I) i) (-dual B hn y)=y i := by
    rw [←ha.neg_eq,map_neg,LinearMap.neg_apply,neg_neg,pairing]
    simp [Pi.basisFun_apply,Pi.single_apply,mul_ite]
  constructor
  · intro h i hi
    have hm : (Pi.basisFun (ZMod p) I) i ∈ retained mask :=
      Submodule.subset_span ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
    exact (pa i).symm.trans (h _ hm)
  · intro h
    have hs : retained mask ≤ LinearMap.ker (B.flip (-dual B hn y)) := by
      apply Submodule.span_le.mpr
      rintro z ⟨i,hi,rfl⟩
      exact (pa i).trans (h i (mem_filter.mp hi).2)
    exact fun z hz => LinearMap.mem_ker.mp (hs hz)

def erase (mask : I → Bool) : E →ₗ[ZMod p] E where
  toFun y i := if mask i then 0 else y i
  map_add' y z := by ext i; cases hi : mask i <;> simp [hi]
  map_smul' c y := by ext i; cases hi : mask i <;> simp [hi]

def sample (B : LinearMap.BilinForm (ZMod p) E) (ha : B.IsAlt) (hn : B.Nondegenerate) (mask : I → Bool) :
    E →ₗ[ZMod p] (B.orthogonal (retained mask)) where
  toFun y := ⟨-dual B hn (erase mask y), (annihilator B ha hn mask _).mpr (fun i hi => by simp [erase,hi])⟩
  map_add' y z := by ext1; simp [neg_add_rev,add_comm]
  map_smul' c y := by ext1; simp







end Nonadditivity.DualMask


