-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_literalMovieChronology_of_nonoverlapping_bands
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T12:21:00.870954+00:00
-- url     : https://prove2.me/submissions/0a93852a-3ef3-4f52-a159-73e1a7953961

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
import Definitions.hex_eb.hex_c0.Def_RectangleTilingsMovieCutGrid
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Theorems.hex_80.hex_4b.Thm_ContinuousRectangleTilings_exists_literalMovieChronology_of_cuts

/-!
# Literal chronological cells of the actual movie cut grid

Increasing actual cut levels give a bounded finite chronology. Every
reserved event or collector interval is retained whole, and every cell
has its literal periodic height and adjacent physical endpoints.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical



namespace LiteralMovieChronology

variable {start finish : ℤ} {M : ℕ+} (C : LiteralMovieChronology start finish M)



























end LiteralMovieChronology



/-- The chronology of the actual event bands and the reserved free
collector has a uniform finite length; no reserved band is subdivided. -/
theorem exists_literalMovieChronology_of_nonoverlapping_bands_p2mProof_56bedda40d2e {ι : Type*} (I : Finset ι)
    (band : ι → EventInterval) (start finish : ℤ) (M : ℕ+)
    (hOrder : start ≤ finish) (hFinish : finish ≡ start [ZMOD (M : ℤ)])
    (hBand : ∀ p ∈ I, start ≤ (band p).lower ∧ (band p).lower < (band p).upper ∧ (band p).upper ≤ finish)
    (hPhase : ∀ p ∈ I, (band p).lower ≡ start [ZMOD (M : ℤ)] ∧ (band p).upper ≡ start [ZMOD (M : ℤ)])
    (hApart : (I : Set ι).Pairwise fun p q =>
      (band p).upper ≤ (band q).lower ∨ (band q).upper ≤ (band p).lower) :
    ∃ C : LiteralMovieChronology start finish M,
      C.count ≤ 2 * I.card + 1 ∧ ∀ p ∈ I, ∃ k < C.count, C.cell k = band p := by
  let cuts := insert start (insert finish (I.image (fun p => (band p).lower) ∪ I.image (fun p => (band p).upper)))
  have hStart : start ∈ cuts := Finset.mem_insert_self _ _
  have hFinishMem : finish ∈ cuts := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hRead (z : ℤ) (hz : z ∈ cuts) :
      z = start ∨ z = finish ∨ ∃ p ∈ I, z = (band p).lower ∨ z = (band p).upper := by
    rcases Finset.mem_insert.mp hz with h | h
    · exact Or.inl h
    rcases Finset.mem_insert.mp h with h | h
    · exact Or.inr (Or.inl h)
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨p, hp, he⟩ := Finset.mem_image.mp h
      exact Or.inr (Or.inr ⟨p, hp, Or.inl he.symm⟩)
    · obtain ⟨p, hp, he⟩ := Finset.mem_image.mp h
      exact Or.inr (Or.inr ⟨p, hp, Or.inr he.symm⟩)
  have hBounds (z : ℤ) (hz : z ∈ cuts) : start ≤ z ∧ z ≤ finish := by
    rcases hRead z hz with rfl | rfl | ⟨p, hp, (rfl | rfl)⟩
    · exact ⟨le_rfl, hOrder⟩
    · exact ⟨hOrder, le_rfl⟩
    · exact ⟨(hBand p hp).1, (hBand p hp).2.1.le.trans (hBand p hp).2.2⟩
    · exact ⟨(hBand p hp).1.trans (hBand p hp).2.1.le, (hBand p hp).2.2⟩
  have hCutPhase (z : ℤ) (hz : z ∈ cuts) : z ≡ start [ZMOD (M : ℤ)] := by
    rcases hRead z hz with rfl | rfl | ⟨p, hp, (rfl | rfl)⟩
    · rfl
    · exact hFinish
    · exact (hPhase p hp).1
    · exact (hPhase p hp).2
  obtain ⟨C, hCount, _, hReadCell⟩ := exists_literalMovieChronology_of_cuts cuts start finish M
    hStart hFinishMem hBounds hCutPhase
  have hN : cuts.card ≤ 2 * I.card + 2 := by
    let U := I.image (fun p => (band p).lower) ∪ I.image (fun p => (band p).upper)
    have ha : cuts.card ≤ (insert finish U).card + 1 := Finset.card_insert_le _ _
    have hb := Finset.card_insert_le finish U
    have hc : U.card ≤ I.card + I.card := (Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    omega
  refine ⟨C, by omega, fun p hp => hReadCell (band p) ?_⟩
  refine ⟨?_, ?_, (hBand p hp).2.1, ?_⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)))
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)))
  · intro z hz hZ
    obtain ⟨hBL, hPos, hBU⟩ := hBand p hp
    rcases hRead z hz with rfl | rfl | ⟨q, hq, hQ⟩
    · omega
    · omega
    · by_cases he : p = q
      · subst q
        rcases hQ with h | h <;> omega
      · have hSep := hApart hp hq he
        have hOrd := (band q).ordered
        rcases hSep with h | h <;> rcases hQ with hh | hh <;> omega



end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_literalMovieChronology_of_nonoverlapping_bands_p2mProof_56bedda40d2e := @ContinuousRectangleTilings.exists_literalMovieChronology_of_nonoverlapping_bands_p2mProof_56bedda40d2e
