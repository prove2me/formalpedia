-- Prove2me | Definitions.hex_f0.hex_13.Def_RectangleTilingsCyclicReduction
-- name    : RectangleTilingsCyclicReduction
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:07:04.431241+00:00
-- url     : https://prove2.me/theorems/f013508c-97f1-521a-84d8-5b37004c22e5
-- title:
--   RectangleTilingsCyclicReduction

import Mathlib.Tactic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.Data.ZMod.Basic
import Init
import Definitions.hex_26.hex_6b.Def_RectangleTilingsReducedWords

/-!
# Cyclic reduction in the actual free product

Matching endpoint factors can be rotated together, strictly shortening the
normal form. Finite descent therefore gives an identity, a factor element,
or a nonempty reduced word with different endpoint factors.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings.ReducedWords

open Monoid.CoprodI

universe u v

section Indexed

variable {ι : Type u} {M : ι → Type v} [∀ i, Group (M i)]
    [DecidableEq ι] [∀ i, DecidableEq (M i)]







/-- The three possible cyclic cores, including the empty indexed family. -/
def IsIndexedCyclicCore (g : Monoid.CoprodI M) : Prop :=
  g = 1 ∨ (∃ (i : ι) (a : M i), g = Monoid.CoprodI.of a) ∨
    ∃ (i j : ι) (w : NeWord M i j), i ≠ j ∧ g = w.prod



end Indexed

section WordSizes

variable {ι : Type u} {M : ι → Type v} [∀ i, Monoid (M i)]







end WordSizes

section Binary

variable (A B : Type u) [Group A] [Group B]

@[simp] theorem binaryIndexedEquiv_inl (a : A) :
    binaryIndexedEquiv A B (Monoid.Coprod.inl a) =
      Monoid.CoprodI.of (M := Factor A B) (i := false) a := by
  change binaryToIndexed A B (Monoid.Coprod.inl a) = _
  rw [binaryToIndexed, Monoid.Coprod.lift_apply_inl]
  rfl

@[simp] theorem binaryIndexedEquiv_inr (b : B) :
    binaryIndexedEquiv A B (Monoid.Coprod.inr b) =
      Monoid.CoprodI.of (M := Factor A B) (i := true) b := by
  change binaryToIndexed A B (Monoid.Coprod.inr b) = _
  rw [binaryToIndexed, Monoid.Coprod.lift_apply_inr]
  rfl

@[simp] theorem binaryIndexedEquiv_symm_of_false (a : A) :
    (binaryIndexedEquiv A B).symm
      (Monoid.CoprodI.of (M := Factor A B) (i := false) a) = Monoid.Coprod.inl a := by
  change indexedToBinary A B (Monoid.CoprodI.of (M := Factor A B) (i := false) a) = _
  exact Monoid.CoprodI.lift_of (M := Factor A B) (i := false) _ a

@[simp] theorem binaryIndexedEquiv_symm_of_true (b : B) :
    (binaryIndexedEquiv A B).symm
      (Monoid.CoprodI.of (M := Factor A B) (i := true) b) = Monoid.Coprod.inr b := by
  change indexedToBinary A B (Monoid.CoprodI.of (M := Factor A B) (i := true) b) = _
  exact Monoid.CoprodI.lift_of (M := Factor A B) (i := true) _ b

/-- Cyclic cores expressed in the primary binary coproduct. -/
def IsCyclicCore (c : Monoid.Coprod A B) : Prop :=
  c = 1 ∨ (∃ a : A, c = Monoid.Coprod.inl a) ∨ (∃ b : B, c = Monoid.Coprod.inr b) ∨
    ∃ (i j : Bool) (w : NeWord (Factor A B) i j),
      i ≠ j ∧ c = (binaryIndexedEquiv A B).symm w.prod

variable [DecidableEq A] [DecidableEq B]



end Binary

section Projection

variable (A B : Type u) [Group A] [Group B]

/-- Projection to the second free-product factor. -/
def rightProjection : Monoid.Coprod A B →* B := Monoid.Coprod.lift 1 (.id B)

@[simp] theorem rightProjection_inl (a : A) : rightProjection A B (Monoid.Coprod.inl a) = 1 :=
  Monoid.Coprod.lift_apply_inl _ _ a

@[simp] theorem rightProjection_inr (b : B) : rightProjection A B (Monoid.Coprod.inr b) = b :=
  Monoid.Coprod.lift_apply_inr _ _ b







end Projection

section CommutativeProjection

variable (A B : Type u) [Group A] [CommGroup B]

@[simp] theorem rightProjection_conjugate (a c : Monoid.Coprod A B) :
    rightProjection A B (a * c * a⁻¹) = rightProjection A B c := by
  simp [mul_assoc]

variable [DecidableEq A] [DecidableEq B]





end CommutativeProjection

end ContinuousRectangleTilings.ReducedWords

namespace ContinuousRectangleTilings.BarFreeProduct







end ContinuousRectangleTilings.BarFreeProduct


