-- Prove2me | solution 1 for Nonadditivity.DeterministicCatalogue.exceptional_sites
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:12:42.414742+00:00
-- url     : https://prove2.me/submissions/0f1a347d-38a9-496f-9d88-5b65c9e27de0

import Definitions.hex_39.hex_10.Def_CapacityGap_DeterministicCatalogueCounting
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Real.Sqrt
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-! Exact counts in the same finite sets of upper entries as the probability bounds. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue

open Finset
open scoped Classical

variable (p : ℕ) [Fact p.Prime]









theorem count_eq_card (h : ℕ) : count p h = (nonsingular p (2*h)).card := by
  simpa using Fintype.card_congr (rankEquiv p h)

private def selectedRanks (h : ℕ) (P : (RandomForm.UpperPairs (Fin (2*h)) → ZMod p) → Prop) :
    {k : Fin (count p h) // P (upper p (catalogue p h k))} ≃
    ↥((nonsingular p (2*h)).filter P) :=
  ((rankEquiv p h).subtypeEquiv (p := fun k => P (upper p (catalogue p h k)))
    (q := fun J => P J.val) (fun _ => Iff.rfl)).trans
    ((Equiv.subtypeSubtypeEquivSubtypeInter _ _).trans
      (Equiv.subtypeEquivRight fun _ => Finset.mem_filter.symm))







private def taggedKeys {p h q f : ℕ} (P : Fin (count p h) → Prop) :
    (Fin (2*h) × Fin q × {k // P k}) ≃ {i : Key p h q f // Nonadditivity.DeterministicCatalogue.tagged P i} where
  toFun x := ⟨.inl (x.1,x.2.1,x.2.2.val), x.2.2.property⟩
  invFun
    | ⟨.inl (i,r,k),hk⟩ => (i,r,⟨k,hk⟩)
    | ⟨.inr _,hk⟩ => False.elim hk
  left_inv _ := rfl
  right_inv
    | ⟨.inl (_,_,_),_⟩ => rfl
    | ⟨.inr _,hk⟩ => False.elim hk



/-- Every selected form supplies one block in each copy; padding contributes no sites. -/
theorem passing_sites (H : ℕ)
    (P : (RandomForm.UpperPairs (Fin (2*halfWidth p H)) → ZMod p) → Prop) :
    (univ.filter (sitePasses p H P)).card =
      (2*halfWidth p H)*copies p H*((nonsingular p (2*halfWidth p H)).filter P).card := by
  let h := halfWidth p H
  let T := fun k => P (upper p (catalogue p h k))
  let e := ((site p H).subtypeEquiv (p := sitePasses p H P) (q := Nonadditivity.DeterministicCatalogue.tagged T) (fun _ => Iff.rfl)).trans
    ((taggedKeys T).symm.trans (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _)
      (selectedRanks p h P))))
  rw [← Fintype.card_subtype (sitePasses p H P)]
  have he := Fintype.card_congr e
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.mul_assoc] using he








end Nonadditivity.DeterministicCatalogue

end

/-! Exact counts in the same finite sets of upper entries as the probability bounds. -/

open Nonadditivity
open Nonadditivity.DeterministicCatalogue

open Finset
open scoped Classical

variable (p : ℕ) [Fact p.Prime]

theorem solution (H : ℕ)
    (P : (RandomForm.UpperPairs (Fin (2*halfWidth p H)) → ZMod p) → Prop) :
    (univ.filter (fun i => ¬sitePasses p H P i)).card =
      (2*halfWidth p H)*copies p H*((nonsingular p (2*halfWidth p H)).filter (fun J => ¬P J)).card +
      2*paddingPairs p H := by
  have hi := Finset.card_filter_add_card_filter_not (s := univ) (sitePasses p H P)
  have hj := Finset.card_filter_add_card_filter_not (s := nonsingular p (2*halfWidth p H)) P
  rw [passing_sites, card_univ, Fintype.card_fin] at hi
  rw [← count_eq_card] at hj
  have hz := size p H
  have ha := congrArg (fun x => (2*halfWidth p H)*copies p H*x) hj
  dsimp only at ha
  rw [Nat.mul_add] at ha
  rw [show copies p H * count p (halfWidth p H) * (2 * halfWidth p H) =
    (2 * halfWidth p H)* copies p H * count p (halfWidth p H) by ring] at hz
  omega
