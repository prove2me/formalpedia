-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_freePeriodicMovieInterval_with_rightSlack
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T07:44:34.755951+00:00
-- url     : https://prove2.me/submissions/b529b29f-35e2-4027-9c59-558cdd945520

import Mathlib.Data.Finset.Max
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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering

/-! A reserved periodic interval outside finitely many bounded event bands. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

/-- Bounded occupied bands of arbitrary phase forbid at most one candidate
each. The reserved interval can have a preassigned periodic length and
literal margin on both sides. -/
theorem exists_freePeriodicMovieInterval_with_rightSlack_p2mProof_9c6f886d0b91 {ι : Type*}
    (M : ℕ+) (I : Finset ι) (band : ι → EventInterval)
    (start finish : ℤ) (length bound gap : ℕ) (hLength : (M : ℕ) ∣ length)
    (hBound : ∀ p ∈ I, (band p).width ≤ bound)
    (hWide : ((((I.card + 1) * ((length + bound + 2 * gap + 1) * (M : ℕ)) : ℕ)) : ℤ) ≤ finish - start) :
    ∃ start₀ : ℤ,
      start ≤ start₀ ∧ start₀ + (length : ℤ) + (gap : ℤ) ≤ finish ∧
      start₀ ≡ start [ZMOD (M : ℤ)] ∧ start₀ + (length : ℤ) ≡ start [ZMOD (M : ℤ)] ∧
      ∀ p ∈ I, start₀ + (length : ℤ) + (gap : ℤ) ≤ (band p).lower ∨
        (band p).upper + (gap : ℤ) ≤ start₀ := by
  classical
  let pitch := (length + bound + 2 * gap + 1) * (M : ℕ)
  have hPitch : length + bound + 2 * gap + 1 ≤ pitch := Nat.le_mul_of_pos_right _ M.pos
  let pos (k : Fin (I.card + 1)) := start + ((k.val * pitch : ℕ) : ℤ)
  have hShift (k : Fin (I.card + 1)) : pos k ≡ start [ZMOD (M : ℤ)] := by
    have h : (M : ℕ) ∣ k.val * pitch := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    have hc : (M : ℤ) ∣ ((k.val * pitch : ℕ) : ℤ) := by exact_mod_cast h
    simpa only [pos, add_zero] using (Int.ModEq.refl start).add (Int.modEq_zero_iff_dvd.mpr hc)
  have hExtend (k : Fin (I.card + 1)) : pos k + (length : ℤ) ≡ start [ZMOD (M : ℤ)] := by
    have hc : (M : ℤ) ∣ (length : ℤ) := by exact_mod_cast hLength
    simpa only [add_zero] using (hShift k).add (Int.modEq_zero_iff_dvd.mpr hc)
  have hFit (k : Fin (I.card + 1)) : start ≤ pos k ∧ pos k + (length : ℤ) + (gap : ℤ) ≤ finish := by
    have hw : k.val * pitch + length + gap ≤ (I.card + 1) * pitch := calc
      _ ≤ k.val * pitch + pitch := by omega
      _ = (k.val + 1) * pitch := (Nat.succ_mul _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt k.isLt)
    have hw' : ((k.val * pitch : ℕ) : ℤ) + (length : ℤ) + (gap : ℤ) ≤
        (((I.card + 1) * pitch : ℕ) : ℤ) := by exact_mod_cast hw
    have hb : (((I.card + 1) * pitch : ℕ) : ℤ) ≤ finish - start := hWide
    have h0 : (0 : ℤ) ≤ ((k.val * pitch : ℕ) : ℤ) := Int.natCast_nonneg _
    dsimp only [pos]
    omega
  by_contra hNo
  have hHit (k : Fin (I.card + 1)) :
      ∃ p ∈ I, (band p).lower < pos k + (length : ℤ) + (gap : ℤ) ∧ pos k < (band p).upper + (gap : ℤ) := by
    by_contra! hClear
    exact hNo ⟨pos k, (hFit k).1, (hFit k).2, hShift k, hExtend k, fun p hp => by
      have h := hClear p hp
      omega⟩
  choose blocked hMem hTouches using hHit
  have hDistinct {k l : Fin (I.card + 1)} (hkl : k < l) : blocked k ≠ blocked l := by
    intro he
    have hN := Nat.mul_le_mul_right pitch (Nat.succ_le_of_lt (show k.val < l.val from hkl))
    rw [Nat.succ_mul] at hN
    have hD : ((k.val * pitch : ℕ) : ℤ) + (pitch : ℤ) ≤ ((l.val * pitch : ℕ) : ℤ) := by exact_mod_cast hN
    have hB : (band (blocked k)).upper - (band (blocked k)).lower ≤ (bound : ℤ) := by
      rw [← (band (blocked k)).width_cast]
      exact_mod_cast hBound _ (hMem k)
    have hP : (length : ℤ) + (bound : ℤ) + 2 * (gap : ℤ) + 1 ≤ (pitch : ℤ) := by exact_mod_cast hPitch
    have hk := (hTouches k).1
    have hl := (hTouches l).2
    rw [← he] at hl
    dsimp only [pos] at hk hl
    omega
  let pick (k : Fin (I.card + 1)) : ↥I := ⟨blocked k, hMem k⟩
  have hi : Function.Injective pick := by
    intro k l he
    have hs : blocked k = blocked l := congrArg Subtype.val he
    rcases lt_trichotomy k l with h | h | h
    · exact (hDistinct h hs).elim
    · exact h
    · exact (hDistinct h hs.symm).elim
  have hCard := Fintype.card_le_of_injective pick hi
  simp at hCard



end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_freePeriodicMovieInterval_with_rightSlack_p2mProof_9c6f886d0b91 := @ContinuousRectangleTilings.exists_freePeriodicMovieInterval_with_rightSlack_p2mProof_9c6f886d0b91
