-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_clearRoom_of_bounded_side
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T04:26:22.851487+00:00
-- url     : https://prove2.me/submissions/fdedeaae-2042-4678-893a-0eb202256d16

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
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! A common private room can avoid a finite family of thin projections. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

/-- Each obstacle needs a bounded width in only one direction. The
candidate rooms advance on every axis, so one obstacle rules out at most
one candidate. This also applies to projections of long rectangular rods. -/
theorem exists_clearRoom_of_bounded_side_p2mProof_8c76b6d33c2e {d : ℕ} {ι : Type*} (B : HalfOpenLatticeBox d)
    (I : Finset ι) (H : ι → HalfOpenLatticeBox d) (bound side gap margin : ℕ)
    (hSmall : ∀ p ∈ I, ∃ j, (H p).upper j - (H p).lower j ≤ (bound : ℤ))
    (hWide : ∀ j, ((((I.card + 1) * (side + bound + 2 * gap) + 2 * margin : ℕ)) : ℤ) ≤
      B.upper j - B.lower j) :
    ∃ R : HalfOpenLatticeBox d, (∀ j, R.upper j - R.lower j = (side : ℤ)) ∧
      (∀ j, B.lower j + (margin : ℤ) ≤ R.lower j ∧ R.upper j + (margin : ℤ) ≤ B.upper j) ∧
      (∀ p ∈ I, R.SeparatedBy (H p) (gap : ℤ)) := by
  classical
  let pitch := side + bound + 2 * gap
  let position (k : Fin (I.card + 1)) (j : Fin d) := B.lower j + (margin : ℤ) + ((k.val * pitch : ℕ) : ℤ)
  let room (k : Fin (I.card + 1)) : HalfOpenLatticeBox d :=
    ⟨position k, fun j => position k j + (side : ℤ)⟩
  have hSize (k : Fin (I.card + 1)) (j : Fin d) : (room k).upper j - (room k).lower j = (side : ℤ) := by
    change position k j + (side : ℤ) - position k j = _
    omega
  have hMargin (k : Fin (I.card + 1)) (j : Fin d) :
      B.lower j + (margin : ℤ) ≤ (room k).lower j ∧ (room k).upper j + (margin : ℤ) ≤ B.upper j := by
    have hp : side ≤ pitch := by dsimp only [pitch]; omega
    have hh : k.val * pitch + side ≤ (I.card + 1) * pitch := by
      refine Nat.le_trans (Nat.add_le_add_left hp _) ?_
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right pitch (Nat.succ_le_of_lt k.isLt)
    have hw := hWide j
    change ((((I.card + 1) * pitch + 2 * margin : ℕ)) : ℤ) ≤ _ at hw
    have hc : ((k.val * pitch : ℕ) : ℤ) + (side : ℤ) ≤ (((I.card + 1) * pitch : ℕ) : ℤ) := by exact_mod_cast hh
    change B.lower j + (margin : ℤ) ≤ position k j ∧ position k j + (side : ℤ) + (margin : ℤ) ≤ B.upper j
    simp only [position, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hw hc ⊢
    constructor <;> omega
  have hGap {k l : Fin (I.card + 1)} (hkl : k < l) (j : Fin d) :
      (room k).upper j + (bound : ℤ) + 2 * (gap : ℤ) ≤ (room l).lower j := by
    have h := Nat.mul_le_mul_right pitch (Nat.succ_le_of_lt (show k.val < l.val from hkl))
    rw [Nat.succ_mul] at h
    have hc : ((k.val * pitch : ℕ) : ℤ) + (pitch : ℤ) ≤ ((l.val * pitch : ℕ) : ℤ) := by exact_mod_cast h
    have he : (pitch : ℤ) = (side : ℤ) + (bound : ℤ) + 2 * (gap : ℤ) := by simp [pitch]
    change position k j + (side : ℤ) + (bound : ℤ) + 2 * (gap : ℤ) ≤ position l j
    rw [he] at hc
    unfold position
    omega
  by_contra hExist
  have hHit (k : Fin (I.card + 1)) : ∃ p ∈ I, ¬ (room k).SeparatedBy (H p) (gap : ℤ) := by
    by_contra! h
    exact hExist ⟨room k, hSize k, hMargin k, h⟩
  choose blocked hMem hBad using hHit
  have hNoPair {k l : Fin (I.card + 1)} (hkl : k < l) (he : blocked k = blocked l) : False := by
    obtain ⟨j, hj⟩ := hSmall _ (hMem k)
    have hs := hGap hkl j
    have hk := hBad k
    have hl := hBad l
    rw [← he] at hl
    have hk' : ¬ ((room k).upper j + (gap : ℤ) ≤ (H (blocked k)).lower j) :=
      fun h => hk ⟨j, Or.inl h⟩
    have hl' : ¬ ((H (blocked k)).upper j + (gap : ℤ) ≤ (room l).lower j) :=
      fun h => hl ⟨j, Or.inr h⟩
    omega
  let chosen (k : Fin (I.card + 1)) : ↥I := ⟨blocked k, hMem k⟩
  have hInjective : Function.Injective chosen := by
    intro k l he
    have h := congrArg Subtype.val he
    rcases lt_trichotomy k l with hkl | hkl | hkl
    · exact (hNoPair hkl h).elim
    · exact hkl
    · exact (hNoPair hkl h.symm).elim
  have h := Fintype.card_le_of_injective chosen hInjective
  simp at h

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_clearRoom_of_bounded_side_p2mProof_8c76b6d33c2e := @ContinuousRectangleTilings.exists_clearRoom_of_bounded_side_p2mProof_8c76b6d33c2e
