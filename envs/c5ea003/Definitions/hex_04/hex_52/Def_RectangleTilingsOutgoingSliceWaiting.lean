-- Prove2me | Definitions.hex_04.hex_52.Def_RectangleTilingsOutgoingSliceWaiting
-- name    : RectangleTilingsOutgoingSliceWaiting
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:43:07.06102+00:00
-- url     : https://prove2.me/theorems/04525960-7a1f-5fb5-99a7-27ea5d1249f6
-- title:
--   RectangleTilingsOutgoingSliceWaiting

import Mathlib.Logic.Equiv.Fin.Basic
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
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_9e.hex_be.Def_RectangleTilingsPositiveMovieSlices
import Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge

/-! A positive event-and-parking stage supplies the positive projected
seed for its following stationary wait.  The seed is its literal last
lattice slice, with exactly the outgoing carrier support and actual
physical/parked reserve.  No separation of individual arrays is used.
-/

set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

namespace PositiveArrayStage

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
  {base : Finset (Site 3)} {input output : ArrayBoundary P movie scale}
  {reserve : Finset (Site 4)} {start : ℤ} {height : ℕ}

theorem outgoingSlice_positive
    (H : PositiveArrayStage base input output reserve start height)
    (hHeight : 0 < height)
    (hInput : ∀ p ∈ input.carriers, input.height p < height)
    (hOutput : ∀ p ∈ output.carriers, output.height p < height)
    (physical : Finset (Site 3))
    (hReserve : projectedRegionSlice movie (start + (height : ℤ) - 1) reserve = physical) :
    physical ⊆ base ∧ output.footprintSupport ⊆ base \ physical ∧
      FiniteRegionTiling (deleteAxisPalette P movie) (base \ (physical ∪ output.footprintSupport)) := by
  let z := start + (height : ℤ) - 1
  have hz : start ≤ z ∧ z < start + (height : ℤ) := by
    have hp := Int.natCast_pos.mpr hHeight
    dsimp only [z]
    omega
  have hBelow : projectedRegionSlice movie z (input.below start) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hh := (mem_projectedRegionSlice movie z _ x).mp hx
    obtain ⟨p, hp, hpx⟩ := Finset.mem_biUnion.mp hh
    have ht := (mem_extrudedRegion _ _ _ _ _).mp hpx
    have hs := Int.ofNat_lt.mpr (hInput p hp)
    simp only [Fin.insertNth_apply_same] at ht
    change start ≤ z ∧ z < start + (input.height p : ℤ) ∧ _ at ht
    dsimp only [z] at ht
    omega
  have hAbove : projectedRegionSlice movie z (output.above start height) = output.footprintSupport := by
    ext x
    constructor
    · intro hx
      have hh := (mem_projectedRegionSlice movie z _ x).mp hx
      obtain ⟨p, hp, hpx⟩ := Finset.mem_biUnion.mp hh
      have ht := (mem_extrudedRegion _ _ _ _ _).mp hpx
      exact Finset.mem_biUnion.mpr ⟨p, hp, by simpa only [Fin.removeNth_insertNth] using ht.2.2⟩
    · intro hx
      obtain ⟨p, hp, hpx⟩ := Finset.mem_biUnion.mp hx
      apply (mem_projectedRegionSlice movie z _ x).mpr
      apply Finset.mem_biUnion.mpr
      refine ⟨p, hp, (mem_extrudedRegion _ _ _ _ _).mpr ?_⟩
      have ho := hOutput p hp
      have hs : (output.height p : ℤ) < height := Int.ofNat_lt.mpr ho
      have ht : ((height - output.height p : ℕ) : ℤ) = (height : ℤ) - output.height p :=
        Nat.cast_sub ho.le
      simp only [Fin.insertNth_apply_same, Fin.removeNth_insertNth]
      change start + (output.height p : ℤ) ≤ z ∧
        z < start + (output.height p : ℤ) + ((height - output.height p : ℕ) : ℤ) ∧ _
      rw [ht]
      exact ⟨by dsimp only [z]; omega, by dsimp only [z]; omega, hpx⟩
  have hBase : projectedRegionSlice movie z (extrudedRegion movie start height base) = base := by
    ext x
    exact (mem_projectedRegionSlice_extrudedRegion movie start z height base x).trans (and_iff_right hz)
  have slice_union (U V : Finset (Site 4)) : projectedRegionSlice movie z (U ∪ V) =
      projectedRegionSlice movie z U ∪ projectedRegionSlice movie z V := by
    ext x
    simp only [mem_projectedRegionSlice, Finset.mem_union]
  have hPositive := H.positive.movieSlice movie z
  rw [projectedRegionSlice_sdiff, hBase, slice_union, slice_union, hReserve, hBelow, hAbove,
    Finset.empty_union] at hPositive
  have hPhysical : physical ⊆ base := by
    intro x hx
    have hxR : x ∈ projectedRegionSlice movie z reserve := by rwa [hReserve]
    have hIn := H.reserveSubset ((mem_projectedRegionSlice movie z _ x).mp hxR)
    have h := (mem_projectedRegionSlice movie z _ x).mpr hIn
    rwa [hBase] at h
  have hSupport : output.footprintSupport ⊆ base \ physical := by
    intro x hx
    have hb : x ∈ base := by
      obtain ⟨p, hp, hpx⟩ := Finset.mem_biUnion.mp hx
      exact (H.outputFits p hp).2 hpx
    refine Finset.mem_sdiff.mpr ⟨hb, ?_⟩
    intro hxP
    have hxR : x ∈ projectedRegionSlice movie z reserve := by rwa [hReserve]
    have hxA : x ∈ projectedRegionSlice movie z (output.above start height) := by rwa [hAbove]
    exact Finset.disjoint_left.mp H.reserveDisjoint ((mem_projectedRegionSlice movie z _ x).mp hxR)
      (Finset.mem_union_right _ ((mem_projectedRegionSlice movie z _ x).mp hxA))
  exact ⟨hPhysical, hSupport, hPositive⟩





/-- In a real constant-inventory parking cell the two literal array
boundaries already partition the full support.  Any interior slice is
a positive waiting seed, with no strictness assumption on their heights.
-/
theorem constantInventory_slice_positive
    {A : ArrayBoundary P movie scale}
    (H : PositiveArrayStage base A A reserve start height)
    (z : ℤ) (hz : start ≤ z ∧ z < start + (height : ℤ))
    (physical : Finset (Site 3)) (hReserve : projectedRegionSlice movie z reserve = physical) :
    physical ⊆ base ∧ A.footprintSupport ⊆ base \ physical ∧
      FiniteRegionTiling (deleteAxisPalette P movie) (base \ (physical ∪ A.footprintSupport)) := by
  have hFull := A.below_union_above_eq_full_support start height (fun p hp => (H.inputFits p hp).1)
  have hPositive := H.positive.movieSlice movie z
  have hBase : projectedRegionSlice movie z (extrudedRegion movie start height base) = base := by
    ext x
    exact (mem_projectedRegionSlice_extrudedRegion movie start z height base x).trans (and_iff_right hz)
  have hFoot : projectedRegionSlice movie z (extrudedRegion movie start height A.footprintSupport) = A.footprintSupport := by
    ext x
    exact (mem_projectedRegionSlice_extrudedRegion movie start z height A.footprintSupport x).trans (and_iff_right hz)
  have hPair : projectedRegionSlice movie z (reserve ∪ extrudedRegion movie start height A.footprintSupport) =
      physical ∪ A.footprintSupport := by
    ext x
    have he : projectedRegionSlice movie z (reserve ∪ extrudedRegion movie start height A.footprintSupport) =
        projectedRegionSlice movie z reserve ∪ projectedRegionSlice movie z
          (extrudedRegion movie start height A.footprintSupport) := by
      ext y
      simp only [mem_projectedRegionSlice, Finset.mem_union]
    rw [he, hReserve, hFoot]
  rw [hFull, projectedRegionSlice_sdiff, hBase, hPair] at hPositive
  have hPhysical : physical ⊆ base := by
    intro x hx
    have hxR : x ∈ projectedRegionSlice movie z reserve := by rwa [hReserve]
    have hxB := (mem_projectedRegionSlice movie z _ x).mpr
      (H.reserveSubset ((mem_projectedRegionSlice movie z _ x).mp hxR))
    rwa [hBase] at hxB
  have hSupport : A.footprintSupport ⊆ base \ physical := by
    intro x hx
    have hb : x ∈ base := by
      obtain ⟨p, hp, hpx⟩ := Finset.mem_biUnion.mp hx
      exact (H.inputFits p hp).2 hpx
    refine Finset.mem_sdiff.mpr ⟨hb, ?_⟩
    intro hxP
    have hxR : x ∈ projectedRegionSlice movie z reserve := by rwa [hReserve]
    have hxA : x ∈ projectedRegionSlice movie z (extrudedRegion movie start height A.footprintSupport) := by rwa [hFoot]
    have hDisj := H.reserveDisjoint
    rw [hFull] at hDisj
    exact Finset.disjoint_left.mp hDisj ((mem_projectedRegionSlice movie z _ x).mp hxR)
      ((mem_projectedRegionSlice movie z _ x).mp hxA)
  exact ⟨hPhysical, hSupport, hPositive⟩

theorem wait_of_constantInventory_slice
    {A : ArrayBoundary P movie scale}
    (H : PositiveArrayStage base A A reserve start height)
    (z : ℤ) (hz : start ≤ z ∧ z < start + (height : ℤ))
    (physical : Finset (Site 3)) (hReserve : projectedRegionSlice movie z reserve = physical)
    (M : ℕ+) (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (waitStart : ℤ) (waitHeight : ℕ) (hWait : 0 < waitHeight) (hPeriod : (M : ℕ) ∣ waitHeight) :
    A.PhaseMatched M (A.periodicRepresentative M) ∧
      (A.periodicRepresentative M).carriers = A.carriers ∧
      (A.periodicRepresentative M).footprintSupport = A.footprintSupport ∧
      PositiveArrayStage base (A.periodicRepresentative M) (A.periodicRepresentative M)
        (extrudedRegion movie waitStart waitHeight physical) waitStart waitHeight := by
  obtain ⟨hPhysical, hSupport, hPositive⟩ := H.constantInventory_slice_positive z hz physical hReserve
  refine ⟨A.periodicRepresentative_phase M, rfl, A.periodicRepresentative_footprintSupport M, ?_⟩
  apply constantInventory_of_projected_tiling M (A.periodicRepresentative M) base physical
    waitStart waitHeight hM hPeriod hPhysical
  · intro p hp
    refine ⟨(Nat.mod_lt _ M.pos).le.trans (Nat.le_of_dvd hWait hPeriod), ?_⟩
    intro x hx
    exact hSupport (Finset.mem_biUnion.mpr ⟨p, hp, hx⟩)
  · simpa only [ArrayBoundary.periodicRepresentative_footprintSupport] using hPositive

end PositiveArrayStage

end ContinuousRectangleTilings.ProjectedArray


