-- Prove2me | Definitions.hex_91.hex_d3.Def_RectangleTilingsGenuineUpperCapBootstrap
-- name    : RectangleTilingsGenuineUpperCapBootstrap
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:22:30.921574+00:00
-- url     : https://prove2.me/theorems/91d30f71-f114-57db-b921-919597a0ac76
-- title:
--   RectangleTilingsGenuineUpperCapBootstrap

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_5e.hex_fa.Def_RectangleTilingsRightEdgeStageSources
import Definitions.hex_85.hex_3d.Def_RectangleTilingsIncomingSliceWaiting
import Definitions.hex_a9.hex_d7.Def_RectangleTilingsActualFinalOutsidePhysical
import Definitions.hex_22.hex_68.Def_RectangleTilingsCapBackwardEventParkingAssembly
import Definitions.hex_37.hex_e7.Def_RectangleTilingsUpperCapRecodingWindow
import Definitions.hex_42.hex_26.Def_RectangleTilingsUniformRealizedUpperCap
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_e3.hex_23.Def_RectangleTilingsRealizedUpperCapMachine
import Definitions.hex_61.hex_5b.Def_RectangleTilingsRealizedUpperCapLookahead
import Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_d5.hex_28.Def_RectangleTilingsPrefixArrayStages
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_bf.hex_33.Def_RectangleTilingsForwardSuffixGapReadback
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_d8.hex_4b.Def_RectangleTilingsActualBackwardEventChronology
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Extend the genuine selected upper cap across its actual event-free
final gap. The seed is the cap's literal first positive slice; no array
room separation, cardinality bound, or additional width is assumed.
-/

set_option autoImplicit false
set_option maxHeartbeats 11000000
noncomputable section

namespace ContinuousRectangleTilings
open ProjectedArray
open scoped Classical

namespace ScheduledMovieRealization.UpperCapMachineOutput
variable {ι κ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  {W : ScheduledMovieRealization S} {pad coarse capWidth : ℕ} {radius space : ℤ}
  {X : UpperCapCollars W pad coarse capWidth radius space} {Rcap : UpperCapRecodingWindow S}
  {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
  {Y : UpperCapLookahead X Rcap regularGuard lookWidth lookReach}
  {scale aperture arrayBound portBound : ℕ} {guard : ℤ}
  {O : κ → HalfOpenLatticeBox 3} {obstacles : Finset κ}
  {rows cols width depth side margin arrayGap machineGap n : ℕ}
  {row : Fin n → Fin rows} {col : Fin n → Fin cols}
  (Z : UpperCapMachineOutput Y scale aperture arrayBound portBound guard
    O obstacles rows cols width depth side margin arrayGap machineGap n row col)

theorem bootstrap_actualUpperCap (hTop : 0 < top)
    (hNest : ∀ p ∈ I, (B p).IsNestedIn A)
    (hM : ∀ T ∈ P, (T movie : ℕ) ∣ (M : ℕ)) :
    ∃ input : ArrayBoundary P movie scale,
      input.PhaseMatched M Z.array ∧ input.carriers = Z.array.carriers ∧
      input.footprintSupport = Z.array.footprintSupport ∧
      S.finalOutsideCut + ((S.finalOutsideWidth + top : ℕ) : ℤ) = A.upper movie ∧
      PositiveArrayStage (projectedLatticeBox A movie).finsetCells input (ArrayBoundary.empty P movie scale)
        ((W.wrappedPhysical ∩ extrudedRegion movie S.finalOutsideCut (S.finalOutsideWidth + top)
          (projectedLatticeBox A movie).finsetCells) ∪
          (Z.channels ∪ extrudedRegion movie S.finalOutsideCut S.finalOutsideWidth Z.capCrossingLanes))
        S.finalOutsideCut (S.finalOutsideWidth + top) := by
  let base := (projectedLatticeBox A movie).finsetCells
  let face := A.upper movie - (top : ℤ)
  have hGapEnd : S.finalOutsideCut + (S.finalOutsideWidth : ℤ) = face := by
    rw [S.finalOutsideWidth_cast]
    dsimp only [face]
    ring
  have hEnd : S.finalOutsideCut + ((S.finalOutsideWidth + top : ℕ) : ℤ) = A.upper movie := by
    rw [Nat.cast_add, S.finalOutsideWidth_cast]
    ring
  by_cases hz : S.finalOutsideWidth = 0
  · have hCut : S.finalOutsideCut = face := by simpa only [hz, Nat.cast_zero, add_zero] using hGapEnd
    refine ⟨Z.array, ⟨rfl, fun _ _ => Nat.ModEq.refl _⟩, rfl, rfl, hEnd, ?_⟩
    have he : extrudedRegion movie face 0 Z.capCrossingLanes = ∅ := by simp [extrudedRegion]
    simpa only [hz, Nat.zero_add, hCut, he, Finset.union_empty] using Z.stage
  have hGap : S.finalOutsideCut < face := by
    have hp := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hz)
    omega
  have hFull := W.finalPhysical_reserve_exact hNest hGap
  let physical := S.finalPhysicalBase
  have hPhysical : physical ⊆ base := by
    apply Finset.biUnion_subset.mpr
    intro p hp
    have hi := (Finset.mem_filter.mp hp).1
    have hn : (projectedLatticeBox (B p) movie).IsNestedIn (projectedLatticeBox A movie) :=
      fun j => hNest p hi (movie.succAbove j)
    exact hn.finsetCells_subset
  have hNativeAt : projectedRegionSlice movie face
      (W.wrappedPhysical ∩ extrudedRegion movie face top base) = physical := by
    have hs := congrArg (projectedRegionSlice movie face) hFull
    have hzCap : face ≤ face ∧ face < face + (top : ℤ) :=
      ⟨le_rfl, lt_add_of_pos_right _ (Int.natCast_pos.mpr hTop)⟩
    have hzFull : S.finalOutsideCut ≤ face ∧ face < S.finalOutsideCut + ((S.finalOutsideWidth + top : ℕ) : ℤ) := by
      have hn := Int.natCast_nonneg S.finalOutsideWidth
      rw [hEnd]
      dsimp only [face]
      exact ⟨by omega, by have hp := Int.natCast_pos.mpr hTop; omega⟩
    rw [projectedRegionSlice_clippedSlab _ _ _ _ _ _ hzFull] at hs
    rw [projectedRegionSlice_clippedSlab _ _ _ _ _ _ hzCap]
    exact hs.symm.trans (by
      ext x
      exact (mem_projectedRegionSlice_extrudedRegion movie S.finalOutsideCut face
        (S.finalOutsideWidth + top) physical x).trans (and_iff_right hzFull))
  have hPortsAt : projectedRegionSlice movie face Z.channels = Z.capCrossingLanes := by
    ext x
    simp only [mem_projectedRegionSlice, ← Z.ports.cover, capCrossingLanes, Finset.mem_biUnion]
    constructor
    · rintro ⟨p, hp, hx⟩
      exact ⟨p, hp, (Z.ports.footprint_mem_iff p x).mpr hx⟩
    · rintro ⟨p, hp, hx⟩
      exact ⟨p, hp, (Z.ports.footprint_mem_iff p x).mp hx⟩
  have hReserveAt : projectedRegionSlice movie face
      ((W.wrappedPhysical ∩ extrudedRegion movie face top base) ∪ Z.channels) =
        physical ∪ Z.capCrossingLanes := by
    have he : projectedRegionSlice movie face
        ((W.wrappedPhysical ∩ extrudedRegion movie face top base) ∪ Z.channels) =
        projectedRegionSlice movie face (W.wrappedPhysical ∩ extrudedRegion movie face top base) ∪
          projectedRegionSlice movie face Z.channels := by
      ext x
      simp only [mem_projectedRegionSlice, Finset.mem_union]
    rw [he, hNativeAt, hPortsAt]
  obtain ⟨hMask, hHeld, hSeed⟩ := Z.stage.incomingSlice_positive hTop
    (fun p hp => by rw [Z.array_heights p hp]; exact hTop)
    (fun p hp => (Finset.notMem_empty p hp).elim) (physical ∪ Z.capCrossingLanes) hReserveAt
  have hGapNative : W.wrappedPhysical ∩ extrudedRegion movie S.finalOutsideCut S.finalOutsideWidth base =
      extrudedRegion movie S.finalOutsideCut S.finalOutsideWidth physical := by
    ext u
    constructor
    · intro hu
      obtain ⟨hw, hs⟩ := Finset.mem_inter.mp hu
      obtain ⟨hl, hh, hb⟩ := (mem_extrudedRegion _ _ _ _ _).mp hs
      have he : u ∈ W.wrappedPhysical ∩ extrudedRegion movie S.finalOutsideCut (S.finalOutsideWidth + top) base :=
        Finset.mem_inter.mpr ⟨hw, (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, by push_cast; omega, hb⟩⟩
      rw [← hFull] at he
      exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, hh, ((mem_extrudedRegion _ _ _ _ _).mp he).2.2⟩
    · intro hu
      obtain ⟨hl, hh, hp⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
      have he : u ∈ extrudedRegion movie S.finalOutsideCut (S.finalOutsideWidth + top) physical :=
        (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, by push_cast; omega, hp⟩
      rw [hFull] at he
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp he).1,
        (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, hh, hPhysical hp⟩⟩
  let held := Z.array.periodicRepresentative M
  have hPhase : held.PhaseMatched M Z.array := ArrayBoundary.phaseMatched_symm (Z.array.periodicRepresentative_phase M)
  have hWait : PositiveArrayStage base held held
      (extrudedRegion movie S.finalOutsideCut S.finalOutsideWidth (physical ∪ Z.capCrossingLanes))
      S.finalOutsideCut S.finalOutsideWidth := by
    apply PositiveArrayStage.constantInventory_of_projected_tiling M held base _ _ _ hM S.finalOutsideWidth_dvd hMask
    · intro p hp
      refine ⟨(Nat.mod_lt _ M.pos).le.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) S.finalOutsideWidth_dvd), ?_⟩
      intro x hx
      exact hHeld (Finset.mem_biUnion.mpr ⟨p, hp, hx⟩)
    · simpa only [ArrayBoundary.periodicRepresentative_footprintSupport] using hSeed
  have hWaitReserve : extrudedRegion movie S.finalOutsideCut S.finalOutsideWidth (physical ∪ Z.capCrossingLanes) =
      (W.wrappedPhysical ∩ extrudedRegion movie S.finalOutsideCut S.finalOutsideWidth base) ∪
        extrudedRegion movie S.finalOutsideCut S.finalOutsideWidth Z.capCrossingLanes := by
    rw [hGapNative]
    ext u
    simp only [Finset.mem_union, mem_extrudedRegion]
    tauto
  rw [hWaitReserve] at hWait
  have hCap : PositiveArrayStage base Z.array (ArrayBoundary.empty P movie scale)
      ((W.wrappedPhysical ∩ extrudedRegion movie face top base) ∪ Z.channels)
      (S.finalOutsideCut + (S.finalOutsideWidth : ℤ)) top := hGapEnd.symm ▸ Z.stage
  have hWhole := hWait.appendFinal hCap hM S.finalOutsideWidth_dvd hPhase
  have hSlabs := (extrudedRegion_append movie base S.finalOutsideCut S.finalOutsideWidth top).2
  rw [hGapEnd] at hSlabs
  have hUnion :
      ((W.wrappedPhysical ∩ extrudedRegion movie S.finalOutsideCut S.finalOutsideWidth base) ∪
        extrudedRegion movie S.finalOutsideCut S.finalOutsideWidth Z.capCrossingLanes) ∪
      ((W.wrappedPhysical ∩ extrudedRegion movie face top base) ∪ Z.channels) =
        (W.wrappedPhysical ∩ extrudedRegion movie S.finalOutsideCut (S.finalOutsideWidth + top) base) ∪
          (Z.channels ∪ extrudedRegion movie S.finalOutsideCut S.finalOutsideWidth Z.capCrossingLanes) := by
    rw [← hSlabs]
    ext u
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto
  rw [hUnion] at hWhole
  exact ⟨held, hPhase, hPhase.1, hPhase.footprintSupport_eq, hEnd, hWhole⟩

end ScheduledMovieRealization.UpperCapMachineOutput
end ContinuousRectangleTilings


