-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_literalMovieChronology_of_cuts
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T08:38:41.410138+00:00
-- url     : https://prove2.me/submissions/ab0252cc-37b5-411b-90f2-6fee51b9eb11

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

theorem exists_literalMovieChronology_of_cuts_p2mProof_7cb70cc7ae1d (cuts : Finset ℤ) (start finish : ℤ) (M : ℕ+)
    (hStart : start ∈ cuts) (hFinish : finish ∈ cuts)
    (hBounds : ∀ z ∈ cuts, start ≤ z ∧ z ≤ finish)
    (hPhase : ∀ z ∈ cuts, z ≡ start [ZMOD (M : ℤ)]) :
    ∃ C : LiteralMovieChronology start finish M,
      C.count + 1 = cuts.card ∧
      (∀ k < C.count, (C.cell k).isCutCell cuts) ∧
      ∀ A : EventInterval, A.isCutCell cuts → ∃ k < C.count, C.cell k = A := by
  have hCard : 0 < cuts.card := Finset.card_pos.mpr ⟨start, hStart⟩
  let E := cuts.orderEmbOfFin (rfl : cuts.card = cuts.card)
  let cut := fun k : ℕ => if hk : k < cuts.card then E ⟨k, hk⟩ else finish
  have hCut (k : ℕ) (hk : k < cuts.card) : cut k = E ⟨k, hk⟩ := dif_pos hk
  have hFirst : E ⟨0, hCard⟩ = start := by
    rw [Finset.orderEmbOfFin_zero rfl hCard]
    exact (Finset.min'_eq_iff cuts _ start).mpr ⟨hStart, fun z hz => (hBounds z hz).1⟩
  have hLast : E ⟨cuts.card - 1, by omega⟩ = finish := by
    rw [Finset.orderEmbOfFin_last rfl hCard]
    exact (Finset.max'_eq_iff cuts _ finish).mpr ⟨hFinish, fun z hz => (hBounds z hz).2⟩
  let C : LiteralMovieChronology start finish M := {
    count := cuts.card - 1
    cut := cut
    origin := (hCut 0 hCard).trans hFirst
    final := (hCut _ (by omega)).trans hLast
    increasing := by
      intro k hk
      rw [hCut k (by omega), hCut (k + 1) (by omega)]
      exact E.strictMono (by change k < k + 1; omega)
    phase := by
      intro k hk
      rw [hCut k (by omega)]
      exact hPhase _ (Finset.orderEmbOfFin_mem cuts rfl _) }
  have hRead (z : ℤ) (hz : z ∈ cuts) : ∃ i : Fin cuts.card, E i = z := by
    let i := (cuts.orderIsoOfFin rfl).symm ⟨z, hz⟩
    exact ⟨i, congrArg Subtype.val ((cuts.orderIsoOfFin rfl).apply_symm_apply ⟨z, hz⟩)⟩
  have hCellLo (k : ℕ) (hk : k < C.count) : (C.cell k).lower = E ⟨k, by dsimp only [C] at hk; omega⟩ :=
    (C.cell_lower hk).trans (hCut _ (by dsimp only [C] at hk; omega))
  have hCellHi (k : ℕ) (hk : k < C.count) : (C.cell k).upper = E ⟨k + 1, by dsimp only [C] at hk; omega⟩ :=
    (C.cell_upper hk).trans (hCut _ (by dsimp only [C] at hk; omega))
  refine ⟨C, by dsimp only [C]; omega, ?_, ?_⟩
  · intro k hk
    refine ⟨?_, ?_, C.cell_positive hk, ?_⟩
    · rw [hCellLo k hk]
      exact Finset.orderEmbOfFin_mem cuts rfl _
    · rw [hCellHi k hk]
      exact Finset.orderEmbOfFin_mem cuts rfl _
    · intro z hz hInside
      obtain ⟨i, hi⟩ := hRead z hz
      rw [hCellLo k hk, hCellHi k hk, ← hi] at hInside
      have hlo := E.lt_iff_lt.mp hInside.1
      have hhi := E.lt_iff_lt.mp hInside.2
      change k < i.val at hlo
      change i.val < k + 1 at hhi
      omega
  · intro A hA
    obtain ⟨i, hi⟩ := hRead A.lower hA.1
    obtain ⟨j, hj⟩ := hRead A.upper hA.2.1
    have hij : i < j := E.lt_iff_lt.mp (by rw [hi, hj]; exact hA.2.2.1)
    have hNext : j.val = i.val + 1 := by
      by_contra hn
      have hMid : i.val + 1 < cuts.card := by have h := j.isLt; change i.val < j.val at hij; omega
      have hz : E ⟨i.val + 1, hMid⟩ ∈ cuts := Finset.orderEmbOfFin_mem cuts rfl _
      apply hA.2.2.2 _ hz
      constructor
      · rw [← hi]
        exact E.strictMono (by change i.val < i.val + 1; omega)
      · rw [← hj]
        exact E.strictMono (by change i.val + 1 < j.val; change i.val < j.val at hij; omega)
    have hk : i.val < C.count := by dsimp only [C]; have h := j.isLt; omega
    refine ⟨i.val, hk, ?_⟩
    apply EventInterval.ext
    · exact (hCellLo _ hk).trans hi
    · rw [hCellHi _ hk]
      have he : (⟨i.val + 1, by dsimp only [C] at hk; omega⟩ : Fin cuts.card) = j := Fin.ext hNext.symm
      rw [he]
      exact hj





end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_literalMovieChronology_of_cuts_p2mProof_7cb70cc7ae1d := @ContinuousRectangleTilings.exists_literalMovieChronology_of_cuts_p2mProof_7cb70cc7ae1d
