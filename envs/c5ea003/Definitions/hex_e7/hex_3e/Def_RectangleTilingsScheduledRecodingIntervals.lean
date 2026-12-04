-- Prove2me | Definitions.hex_e7.hex_3e.Def_RectangleTilingsScheduledRecodingIntervals
-- name    : RectangleTilingsScheduledRecodingIntervals
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:40:26.792493+00:00
-- url     : https://prove2.me/theorems/e73ef5aa-a466-5ab7-b089-1606ed0eed22
-- title:
--   RectangleTilingsScheduledRecodingIntervals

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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_ed.hex_bd.Def_RectangleTilingsEventRecodingWindows
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves

/-! Select each real recoding collar on the collector-facing side of its
original physical band. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)

def towardCollector (C : Finset (PhysicalMovieEvent ι)) : Bool :=
  decide ((S.band C).upper ≤ S.time.lo)

def recodingInterval (C : Finset (PhysicalMovieEvent ι)) : EventInterval :=
  (S.band C).recodingWindow (S.towardCollector C) S.recodingHeight



theorem towardCollector_readback (C : Finset (PhysicalMovieEvent ι)) (hC : C ∈ S.clusters) :
    if S.towardCollector C then
      runBandUpper A movie top (S.band C) + (gap : ℤ) ≤ S.time.lo
    else S.time.lo + (length : ℤ) + (gap : ℤ) ≤ runBandLower A movie bottom (S.band C) := by
  have hc := (S.band C).ordered
  have hl : runBandLower A movie bottom (S.band C) ≤ (S.band C).lower := by
    unfold runBandLower
    split <;> omega
  have hu : (S.band C).upper ≤ runBandUpper A movie top (S.band C) := by
    unfold runBandUpper
    split <;> omega
  have hp := S.band_bounds C hC |>.2.1
  rcases S.time.run_clear C hC with h | h
  · have hN : ¬(S.band C).upper ≤ S.time.lo := by omega
    simpa only [towardCollector, decide_eq_false hN, Bool.false_eq_true, if_false] using h
  · have hY : (S.band C).upper ≤ S.time.lo := by omega
    simpa only [towardCollector, decide_eq_true hY, if_true] using h

theorem recodingInterval_inside (C : Finset (PhysicalMovieEvent ι)) (hC : C ∈ S.clusters) :
    A.lower movie + (bottom : ℤ) ≤ (S.recodingInterval C).lower ∧
      (S.recodingInterval C).upper ≤ A.upper movie - (top : ℤ) := by
  have hB := S.band_bounds C hC
  have hRec := S.towardCollector_readback C hC
  have hGap : (S.recodingHeight : ℤ) ≤ gap := Int.ofNat_le.mpr S.recoding_fits_collector_gap
  have hTime := S.time.within
  have hl : runBandLower A movie bottom (S.band C) ≤ (S.band C).lower := by
    unfold runBandLower
    split <;> omega
  have hu : (S.band C).upper ≤ runBandUpper A movie top (S.band C) := by
    unfold runBandUpper
    split <;> omega
  apply EventInterval.recodingWindow_inside (S.towardCollector C) S.recodingHeight _ _ ⟨hB.1, hB.2.2.1⟩
  cases hd : S.towardCollector C <;> simp only [hd, Bool.false_eq_true, if_false, if_true] at hRec ⊢ <;> omega

theorem recodingInterval_clear (C : Finset (PhysicalMovieEvent ι)) (hC : C ∈ S.clusters) :
    ∀ D ∈ S.clusters, (S.band D).upper ≤ (S.recodingInterval C).lower ∨
      (S.recodingInterval C).upper ≤ (S.band D).lower := by
  intro D hD
  by_cases he : C = D
  · subst D
    cases hd : S.towardCollector C
    · exact Or.inr (by simp only [recodingInterval, hd, EventInterval.recodingWindow, Bool.false_eq_true, if_false, le_refl])
    · exact Or.inl (by simp only [recodingInterval, hd, EventInterval.recodingWindow, if_true, le_refl])
  · have hMem (p : Finset (PhysicalMovieEvent ι)) (hp : p ∈ S.clusters) : p ∈ S.ordered := by
      rw [← S.order_cover, List.mem_toFinset] at hp
      exact hp
    obtain ⟨j, hj, hLeft⟩ := List.getElem_of_mem (hMem C hC)
    obtain ⟨k, hk, hRight⟩ := List.getElem_of_mem (hMem D hD)
    have ne : j ≠ k := by
      intro h
      subst k
      exact he (hLeft.symm.trans hRight)
    rcases lt_or_gt_of_ne ne with h | h
    · have ho := List.pairwise_iff_getElem.mp S.order_recoding_separated j k hj hk h
      rw [hLeft, hRight] at ho
      exact Or.inr (EventInterval.recodingWindow_avoids_laterBand (S.towardCollector C) S.recodingHeight ho).le
    · have ho := List.pairwise_iff_getElem.mp S.order_recoding_separated k j hk hj h
      rw [hLeft, hRight] at ho
      exact Or.inl (EventInterval.laterRecodingWindow_avoids_band (S.towardCollector C) S.recodingHeight ho).le



theorem event_phases (C : Finset (PhysicalMovieEvent ι)) (hC : C ∈ S.clusters) :
    (S.band C).lower ≡ A.lower movie + (bottom : ℤ) [ZMOD (M : ℤ)] ∧
      (S.band C).upper ≡ A.lower movie + (bottom : ℤ) [ZMOD (M : ℤ)] := by
  obtain ⟨k, hk, he⟩ := S.time.event_cells C hC
  let T := S.time.chronology
  change T.cell k = S.band C at he
  rw [← he, T.cell_lower hk, T.cell_upper hk]
  exact ⟨T.phase k hk.le, T.phase (k + 1) (Nat.succ_le_of_lt hk)⟩

theorem recodingInterval_phases (C : Finset (PhysicalMovieEvent ι)) (hC : C ∈ S.clusters) :
    (S.recodingInterval C).lower ≡ A.lower movie + (bottom : ℤ) [ZMOD (M : ℤ)] ∧
      (S.recodingInterval C).upper ≡ A.lower movie + (bottom : ℤ) [ZMOD (M : ℤ)] :=
  EventInterval.recodingWindow_phase (S.band C) (S.towardCollector C)
    S.recodingHeight M (A.lower movie + (bottom : ℤ)) S.recoding_periodic
    (S.event_phases C hC).1 (S.event_phases C hC).2







end ContinuousRectangleTilings.ScheduledDirectionalMovie


