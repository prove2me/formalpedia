-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_taggedEventChronology
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:00:57.483994+00:00
-- url     : https://prove2.me/submissions/d0aade97-f382-4cf1-b978-cc2f22e101fe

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
import Definitions.hex_eb.hex_c0.Def_RectangleTilingsMovieCutGrid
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







theorem cell_positive {k : ℕ} (hk : k < C.count) : (C.cell k).lower < (C.cell k).upper := by
  rw [C.cell_lower hk, C.cell_upper hk]
  exact C.increasing k hk



















end LiteralMovieChronology







end ContinuousRectangleTilings

end

/-! Literal band-endpoint chronologies retain their original event
labels.  Every noninitial gap immediately follows an original band;
there are no synthetic consecutive waiting cells.
-/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

namespace LiteralMovieChronology

variable {start finish : ℤ} {M : ℕ+} (C : LiteralMovieChronology start finish M)

theorem cut_injective_on_count {i j : ℕ} (hi : i ≤ C.count) (hj : j ≤ C.count)
    (he : C.cut i = C.cut j) : i = j := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · have hp := C.increasing i (h.trans_le hj)
    have hm := C.cut_mono h hj
    change C.cut (i + 1) ≤ C.cut j at hm
    omega
  · have hp := C.increasing j (h.trans_le hi)
    have hm := C.cut_mono h hi
    change C.cut (j + 1) ≤ C.cut i at hm
    omega

theorem cell_index_of_lower_eq {i j : ℕ} (hi : i < C.count) (hj : j < C.count)
    (he : (C.cell i).lower = (C.cell j).lower) : i = j := by
  rw [C.cell_lower hi, C.cell_lower hj] at he
  exact C.cut_injective_on_count hi.le hj.le he

theorem gap_preceded_by_band {ι : Type} (I : Finset ι) (band : ι → EventInterval)
    (hBands : ∀ p ∈ I, ∃ j < C.count, C.cell j = band p)
    (hLower : ∀ k < C.count, (C.cell k).lower = start ∨
      ∃ p ∈ I, (C.cell k).lower = (band p).lower ∨ (C.cell k).lower = (band p).upper)
    (k : ℕ) (hk : k < C.count) (hK : 0 < k) (hGap : ∀ p ∈ I, C.cell k ≠ band p) :
    ∃ p ∈ I, C.cell (k - 1) = band p := by
  rcases hLower k hk with he | ⟨p, hp, he | he⟩
  · have h0 := C.increasing 0 (hK.trans hk)
    have hm := C.cut_mono hK hk.le
    change C.cut (0 + 1) ≤ C.cut k at hm
    rw [C.cell_lower hk] at he
    have ho := C.origin
    omega
  · obtain ⟨j, hj, hRead⟩ := hBands p hp
    have hEq : (C.cell k).lower = (C.cell j).lower := he.trans (congrArg EventInterval.lower hRead).symm
    have hIndex := C.cell_index_of_lower_eq hk hj hEq
    exact (hGap p hp (hIndex.symm ▸ hRead)).elim
  · obtain ⟨j, hj, hRead⟩ := hBands p hp
    have hEq : C.cut (j + 1) = C.cut k := by
      rw [← C.cell_upper hj, ← C.cell_lower hk, hRead]
      exact he.symm
    have hIndex := C.cut_injective_on_count (by omega) hk.le hEq
    have hjk : j = k - 1 := by omega
    exact ⟨p, hp, hjk ▸ hRead⟩

end LiteralMovieChronology

theorem exists_taggedEventChronology_p2mProof_9eb2540bdbee {ι : Type} (I : Finset ι) (band : ι → EventInterval)
    (start finish : ℤ) (M : ℕ+) (hOrder : start ≤ finish)
    (hFinish : finish ≡ start [ZMOD (M : ℤ)])
    (hBand : ∀ p ∈ I, start ≤ (band p).lower ∧ (band p).lower < (band p).upper ∧ (band p).upper ≤ finish)
    (hPhase : ∀ p ∈ I, (band p).lower ≡ start [ZMOD (M : ℤ)] ∧ (band p).upper ≡ start [ZMOD (M : ℤ)])
    (hApart : (I : Set ι).Pairwise fun p q => (band p).Separated (band q)) :
    ∃ C : LiteralMovieChronology start finish M,
      C.count ≤ 2 * I.card + 1 ∧
      (∀ p ∈ I, ∃ k < C.count, C.cell k = band p) ∧
      ∀ k < C.count, 0 < k → (∀ p ∈ I, C.cell k ≠ band p) →
        ∃ p ∈ I, C.cell (k - 1) = band p := by
  let cuts := insert start (insert finish (I.image (fun p => (band p).lower) ∪ I.image (fun p => (band p).upper)))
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
  obtain ⟨C, hCount, hCells, read⟩ := exists_literalMovieChronology_of_cuts cuts start finish M
    (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hBounds hCutPhase
  have hSize : cuts.card ≤ 2 * I.card + 2 := by
    have ha := Finset.card_insert_le start (insert finish
      (I.image (fun p => (band p).lower) ∪ I.image (fun p => (band p).upper)))
    have hb := Finset.card_insert_le finish (I.image (fun p => (band p).lower) ∪ I.image (fun p => (band p).upper))
    have hc := Finset.card_union_le (I.image (fun p => (band p).lower)) (I.image (fun p => (band p).upper))
    have hd : (I.image (fun p => (band p).lower)).card ≤ I.card := Finset.card_image_le
    have he : (I.image (fun p => (band p).upper)).card ≤ I.card := Finset.card_image_le
    dsimp only [cuts]
    omega
  have hBands (p : ι) (hp : p ∈ I) : ∃ k < C.count, C.cell k = band p := by
    apply read (band p)
    refine ⟨?_, ?_, (hBand p hp).2.1, ?_⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)))
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)))
    · intro z hz hZ
      rcases hRead z hz with rfl | rfl | ⟨q, hq, hQ⟩
      · have h := hBand p hp
        omega
      · have h := hBand p hp
        omega
      · by_cases he : p = q
        · subst q
          rcases hQ with h | h <;> omega
        · have hSep := hApart hp hq he
          have hOrd := (band q).ordered
          rcases hSep with h | h <;> rcases hQ with hh | hh <;> omega
  refine ⟨C, by omega, hBands, ?_⟩
  apply C.gap_preceded_by_band I band hBands
  intro k hk
  rcases hRead _ (hCells k hk).1 with he | he | hp
  · exact Or.inl he
  · have hUpper := (C.cell_bounds hk).2
    have hPos := C.cell_positive hk
    omega
  · exact Or.inr hp

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_taggedEventChronology_p2mProof_9eb2540bdbee := @ContinuousRectangleTilings.exists_taggedEventChronology_p2mProof_9eb2540bdbee
