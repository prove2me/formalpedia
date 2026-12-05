-- Prove2me | Definitions.hex_a4.hex_8d.Def_CapacityGap_CoreTensor
-- name    : CapacityGap_CoreTensor
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:58:25.985596+00:00
-- url     : https://prove2.me/theorems/a48d1f8b-f1cc-5716-8402-d5beec90c31b
-- title:
--   Tensor factors on a completed core, for the same physical Weyl representation
-- statement:
--   Tensor factors on a completed core, for the same physical Weyl representation.
--
--   A matrix realization of a Weyl law on a specified register. Tensor products of the two Weyl systems give a representation with the correct phase on the full displacement space.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/CoreTensor.lean

import Definitions.hex_6f.hex_fa.Def_CapacityGap_CoreCompletion
import Definitions.hex_fe.hex_20.Def_CapacityGap_PhysicalWeyl
import Definitions.hex_1b.hex_01.Def_CapacityGap_WeylBasis
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Hermitian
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

namespace Nonadditivity.WeylEquivalence
end Nonadditivity.WeylEquivalence

/-! Tensor factors on a completed core, for the same physical Weyl representation. -/
noncomputable section
namespace Nonadditivity.CoreTensor
open Finset Submodule
open scoped Classical Matrix Kronecker

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [DecidableEq V]

/-- A matrix realization of a Weyl law on a specified register. -/
structure Representation (B : LinearMap.BilinForm (ZMod p) V) (d : Type*) [Fintype d] [DecidableEq d] where
  W : V → Matrix d d ℂ
  zero : W 0=1
  mul : ∀ v w, W v * W w = ZMod.stdAddChar (B v w/2) • W (v+w)
  adjoint : ∀ v, W (-v)=(W v)ᴴ
  trace : ∀ v, (W v).trace=if v=0 then (Fintype.card d:ℂ) else 0



variable {d e : Type*} [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
/-- Tensor products of the two Weyl systems give a representation with the
correct phase on the full displacement space. -/
def tensor (B : LinearMap.BilinForm (ZMod p) V) (ha : B.IsAlt) (S : Submodule (ZMod p) V)
    (hc : IsCompl S (B.orthogonal S)) (A : Representation (B.restrict S) d)
    (C : Representation (B.restrict (B.orthogonal S)) e) : Representation B (d × e) := by
  let f := (S.prodEquivOfIsCompl (B.orthogonal S) hc).symm
  have split (v : V) : (f v).1.val + (f v).2.val = v := (S.prodEquivOfIsCompl (B.orthogonal S) hc).apply_symm_apply v
  have cross (s : S) (t : B.orthogonal S) : B s.val t.val=0 := t.property s.val s.property
  have phase (v w : V) : B v w = B (f v).1.val (f w).1.val + B (f v).2.val (f w).2.val := by
    calc
      _ = B ((f v).1.val+(f v).2.val) ((f w).1.val+(f w).2.val) := by rw [split,split]
      _ = _ := by simp [map_add,cross,ha.isRefl _ _ (cross (f w).1 (f v).2)]
  refine ⟨fun v => A.W (f v).1 ⊗ₖ C.W (f v).2,?_,?_,?_,?_⟩
  · simp [A.zero,C.zero]
  · intro v w
    rw [phase v w]
    simp only [←Matrix.mul_kronecker_mul,A.mul,C.mul,map_add,Prod.fst_add,Prod.snd_add,
      Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul,add_div,AddChar.map_add_eq_mul]
    rw [mul_comm (ZMod.stdAddChar _) (ZMod.stdAddChar _)]
    rfl
  · intro v
    simp [A.adjoint,C.adjoint,Matrix.conjTranspose_kronecker]
  · intro v
    simp only [Matrix.trace_kronecker,A.trace,C.trace,Fintype.card_prod,Nat.cast_mul]
    by_cases h : v=0
    · simp [h]
    · have hne : f v ≠ 0 := (map_ne_zero_iff _ f.injective).mpr h
      have hh : (f v).1≠0 ∨ (f v).2≠0 := by
        by_contra! hh
        exact hne (Prod.ext hh.1 hh.2)
      rcases hh with hh|hh <;> simp [h,hh]





end Nonadditivity.CoreTensor


