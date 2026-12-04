-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_uniformUnaryParkingChronology
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T08:38:44.00429+00:00
-- url     : https://prove2.me/submissions/62773fc3-a9f8-47d7-bf39-f6a515692767

import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering

/-! Reserve one chronological parking cell per source using a fixed
early slot width. An arbitrary periodic excess can be assigned to
the last literal cell without changing the earlier slots. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_uniformUnaryParkingChronology_p2mProof_6f9c7dabbb2f (M : ℕ+) (minimum : ℕ) :
    ∃ slot : ℕ, 0 < slot ∧ minimum ≤ slot ∧ (M : ℕ) ∣ slot ∧
    ∀ (count : ℕ) (start finish : ℤ),
      (0 < count ∨ start = finish) →
      (count * slot : ℕ) ≤ finish - start →
      finish ≡ start [ZMOD (M : ℤ)] →
      ∃ C : LiteralMovieChronology start finish M, C.count = count ∧
        (∀ k < C.count, slot ≤ (C.cell k).width) ∧
        (∀ k, k + 1 < C.count → (C.cell k).width = slot) := by
  let slot := (M : ℕ) * (minimum + 1)
  have hPos : 0 < slot := Nat.mul_pos M.pos (Nat.succ_pos _)
  have hMin : minimum ≤ slot := by
    have h := Nat.mul_le_mul_right (minimum + 1) M.pos
    simp only [Nat.one_mul] at h
    exact (Nat.le_succ _).trans h
  have hPeriod : (M : ℕ) ∣ slot := dvd_mul_right _ _
  refine ⟨slot, hPos, hMin, hPeriod, ?_⟩
  intro count start finish hNon hWide hPhase
  let cut (k : ℕ) := if k < count then start + ((k * slot : ℕ) : ℤ) else finish
  have hZero : cut 0 = start := by
    rcases hNon with h | h
    · simp [cut, h]
    · simp [cut, h]
  have hInc (k : ℕ) (hk : k < count) : cut k < cut (k + 1) := by
    rw [show cut k = start + ((k * slot : ℕ) : ℤ) from if_pos hk]
    have h : (((k + 1) * slot : ℕ) : ℤ) = ((k * slot : ℕ) : ℤ) + (slot : ℤ) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.cast_add]
    have hp : 0 < (slot : ℤ) := Int.ofNat_lt.mpr hPos
    by_cases hl : k + 1 < count
    · rw [show cut (k + 1) = start + (((k + 1) * slot : ℕ) : ℤ) from if_pos hl, h]
      omega
    · have he : k + 1 = count := by omega
      rw [show cut (k + 1) = finish from if_neg hl]
      rw [he] at h
      omega
  have hCutPhase (k : ℕ) (_ : k ≤ count) : cut k ≡ start [ZMOD (M : ℤ)] := by
    by_cases h : k < count
    · have hD : (M : ℤ) ∣ ((k * slot : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right hPeriod k)
      rw [show cut k = start + ((k * slot : ℕ) : ℤ) from if_pos h]
      simpa only [add_zero] using (Int.ModEq.refl start).add (Int.modEq_zero_iff_dvd.mpr hD)
    · rw [show cut k = finish from if_neg h]
      exact hPhase
  let C : LiteralMovieChronology start finish M :=
    ⟨count, cut, hZero, if_neg (lt_irrefl _), hInc, hCutPhase⟩
  have width (k : ℕ) (hk : k < count) :
      ((C.cell k).width : ℤ) = cut (k + 1) - (start + ((k * slot : ℕ) : ℤ)) := by
    rw [EventInterval.width_cast, C.cell_upper hk, C.cell_lower hk]
    change cut (k + 1) - cut k = _
    rw [show cut k = start + ((k * slot : ℕ) : ℤ) from if_pos hk]
  refine ⟨C, rfl, ?_, ?_⟩
  · intro k hk
    have hc : k < count := hk
    have he := width k hc
    apply Int.ofNat_le.mp
    rw [he]
    have h : (((k + 1) * slot : ℕ) : ℤ) = ((k * slot : ℕ) : ℤ) + (slot : ℤ) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.cast_add]
    by_cases hl : k + 1 < count
    · rw [show cut (k + 1) = start + (((k + 1) * slot : ℕ) : ℤ) from if_pos hl, h]
      omega
    · have hs : k + 1 = count := by omega
      rw [hs] at h
      rw [show cut (k + 1) = finish from if_neg hl]
      omega
  · intro k hk
    have hk₀ : k < count := Nat.lt_of_succ_lt hk
    apply Int.ofNat_inj.mp
    rw [width k hk₀, show cut (k + 1) = start + (((k + 1) * slot : ℕ) : ℤ) from if_pos hk,
      Nat.add_mul, Nat.one_mul, Nat.cast_add]
    omega

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_uniformUnaryParkingChronology_p2mProof_6f9c7dabbb2f := @ContinuousRectangleTilings.exists_uniformUnaryParkingChronology_p2mProof_6f9c7dabbb2f
