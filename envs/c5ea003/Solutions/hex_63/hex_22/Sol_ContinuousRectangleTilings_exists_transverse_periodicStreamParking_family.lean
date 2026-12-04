-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_transverse_periodicStreamParking_family
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T04:30:58.210482+00:00
-- url     : https://prove2.me/submissions/2dc446f6-6cf9-4635-ba80-660001b985f1

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Definitions.hex_91.hex_80.Def_RectangleTilingsTransverseStreamParking
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Theorems.hex_83.hex_b9.Thm_ContinuousRectangleTilings_exists_transverse_periodicStreamParking

/-! Actual residue-correct parking lanes for long streams. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings





/-- All parked streams have disjoint literal supports. New lanes avoid
the entire future obstacle family and every previously chosen lane. -/
theorem exists_transverse_periodicStreamParking_family_p2mProof_b552ef7422c2 {ι κ : Type*}
    (ambient : HalfOpenLatticeBox 3) (M : ℕ+) (I : Finset ι)
    (source : ι → HalfOpenLatticeBox 3) (normal : ι → Fin 3)
    (J : Finset κ) (H : κ → HalfOpenLatticeBox 3) (bound width gap margin : ℕ)
    (hSource : ∀ p ∈ I, (source p).IsNestedIn ambient)
    (hWidth : ∀ p ∈ I, ∀ j ≠ normal p, (source p).upper j - (source p).lower j ≤ (width : ℤ))
    (hSmall : ∀ q ∈ J, ∃ n : Fin 3, ∀ j ≠ n, (H q).upper j - (H q).lower j ≤ (bound : ℤ))
    (hClear : ∀ j, ((((J.card + I.card + 1) * (width + (M : ℕ) + max bound width + 2 * gap) +
      2 * margin : ℕ)) : ℤ) ≤ ambient.upper j - ambient.lower j) :
    ∃ shift : ι → Site 3,
      let parked (p : ι) := (source p).translate (shift p)
      (∀ p ∈ I, shift p (normal p) = 0 ∧ (∀ j, (M : ℤ) ∣ shift p j) ∧
        (parked p).IsNestedIn ambient ∧
        (∀ j ≠ normal p, ambient.lower j + (margin : ℤ) ≤ (parked p).lower j ∧
          (parked p).upper j + (margin : ℤ) ≤ ambient.upper j) ∧
        (∀ q ∈ J, (parked p).SeparatedBy (H q) (gap : ℤ))) ∧
      (I : Set ι).Pairwise fun p q => (parked p).SeparatedBy (parked q) (gap : ℤ) := by
  classical
  have other : ∀ a b : Fin 3, ∃ j : Fin 3, j ≠ a ∧ j ≠ b := by decide
  induction I using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert p I hp ih =>
    let pitch := width + (M : ℕ) + max bound width + 2 * gap
    have hRoom (j : Fin 3) : ((((J.card + I.card + 1) * pitch + 2 * margin : ℕ)) : ℤ) ≤
        ambient.upper j - ambient.lower j := by
      apply le_trans _ (hClear j)
      exact Int.ofNat_le.mpr (Nat.add_le_add_right
        (Nat.mul_le_mul_right pitch (by rw [Finset.card_insert_of_notMem hp]; omega)) _)
    have hS (q : ι) (hq : q ∈ I) := hSource q (Finset.mem_insert_of_mem hq)
    have hW (q : ι) (hq : q ∈ I) := hWidth q (Finset.mem_insert_of_mem hq)
    obtain ⟨oldShift, hOld, hOldPair⟩ := ih hS hW hRoom
    let old (q : ι) := (source q).translate (oldShift q)
    let O := J.disjSum I
    let obs : κ ⊕ ι → HalfOpenLatticeBox 3 := Sum.elim H old
    have hObs (q : κ ⊕ ι) (hq : q ∈ O) : ∃ j ≠ normal p,
        (obs q).upper j - (obs q).lower j ≤ ((max bound width : ℕ) : ℤ) := by
      cases q with
      | inl q =>
        obtain ⟨n, hn⟩ := hSmall q (Finset.inl_mem_disjSum.mp hq)
        obtain ⟨j, hpj, hqj⟩ := other (normal p) n
        exact ⟨j, hpj, (hn j hqj).trans (Int.ofNat_le.mpr (le_max_left _ _))⟩
      | inr q =>
        obtain ⟨j, hpj, hqj⟩ := other (normal p) (normal q)
        refine ⟨j, hpj, ?_⟩
        have hw := hW q (Finset.inr_mem_disjSum.mp hq) j hqj
        have hf : (width : ℤ) ≤ ((max bound width : ℕ) : ℤ) := Int.ofNat_le.mpr (le_max_right _ _)
        change oldShift q j + (source q).upper j - (oldShift q j + (source q).lower j) ≤ _
        omega
    obtain ⟨s, hN, hM, hNested, hMargin, hAvoid⟩ :=
      exists_transverse_periodicStreamParking ambient (source p) (normal p) M O obs (max bound width) width gap margin
        (hSource p (Finset.mem_insert_self _ _)) (hWidth p (Finset.mem_insert_self _ _)) hObs
        (fun j _ => by simpa only [O, Finset.card_disjSum, pitch] using hRoom j)
    let shift := Function.update oldShift p s
    have hNew q (he : q = p) : shift q = s := by subst q; exact Function.update_self _ _ _
    have hKeep q (he : q ≠ p) : shift q = oldShift q := Function.update_of_ne he _ _
    refine ⟨shift, ?_, ?_⟩
    · intro q hq
      dsimp only
      rcases eq_or_ne q p with he | he
      · subst q
        rw [hNew p rfl]
        exact ⟨hN, hM, hNested, hMargin, fun r hr => hAvoid (Sum.inl r) (Finset.inl_mem_disjSum.mpr hr)⟩
      · rw [hKeep q he]
        exact hOld q ((Finset.mem_insert.mp hq).resolve_left he)
    · intro q hq r hr hne
      change ((source q).translate (shift q)).SeparatedBy ((source r).translate (shift r)) (gap : ℤ)
      rcases eq_or_ne q p with hq' | hq'
      · subst q
        rw [hNew p rfl, hKeep r (Ne.symm hne)]
        exact hAvoid (Sum.inr r) (Finset.inr_mem_disjSum.mpr ((Finset.mem_insert.mp hr).resolve_left (Ne.symm hne)))
      · rcases eq_or_ne r p with hr' | hr'
        · subst r
          rw [hKeep q hq', hNew p rfl]
          obtain ⟨j, hj⟩ := hAvoid (Sum.inr q) (Finset.inr_mem_disjSum.mpr ((Finset.mem_insert.mp hq).resolve_left hq'))
          exact ⟨j, hj.symm⟩
        · rw [hKeep q hq', hKeep r hr']
          exact hOldPair ((Finset.mem_insert.mp hq).resolve_left hq') ((Finset.mem_insert.mp hr).resolve_left hr') hne

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_transverse_periodicStreamParking_family_p2mProof_b552ef7422c2 := @ContinuousRectangleTilings.exists_transverse_periodicStreamParking_family_p2mProof_b552ef7422c2
