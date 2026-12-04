-- Prove2me | solution 1 for ContinuousRectangleTilings.LiteralCohortTags.ActualOrdinaryBirth.carries_first_cap_array
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T14:17:45.391689+00:00
-- url     : https://prove2.me/submissions/667930c5-f087-4af8-9aba-8d1c79cb9729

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
import Definitions.hex_b5.hex_fc.Def_RectangleTilingsCapInventoryPhases
import Definitions.hex_9d.hex_e2.Def_RectangleTilingsSpatialArrayStages
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_35.hex_ef.Def_RectangleTilingsNativePathContacts
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_e6.hex_50.Def_RectangleTilingsNativeCoreDeliveryChart
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_8b.hex_93.Def_RectangleTilingsStartingCollarStage
import Definitions.hex_d2.hex_9a.Def_RectangleTilingsLiteralMoviePortsUnion
import Definitions.hex_a4.hex_6e.Def_RectangleTilingsLiteralStageLimits
import Definitions.hex_fc.hex_f1.Def_RectangleTilingsGuardNeighborhood
import Definitions.hex_b4.hex_25.Def_RectangleTilingsStartingCollarPieceWidths
import Definitions.hex_28.hex_7b.Def_RectangleTilingsStartingCutPartition
import Definitions.hex_88.hex_c6.Def_RectangleTilingsCohortPhysicalOverlay
import Definitions.hex_5d.hex_09.Def_RectangleTilingsStationaryEnclosureAnnuli
import Definitions.hex_6a.hex_04.Def_RectangleTilingsCohortCoreCover
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_6a.hex_5c.Def_RectangleTilingsLiteralCohortArrayStage
import Definitions.hex_43.hex_cf.Def_RectangleTilingsArrayTimeReversal
import Definitions.hex_85.hex_cb.Def_RectangleTilingsGroupedArrayConverters
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_4b.hex_29.Def_RectangleTilingsScheduledEventEndpointRooms
import Definitions.hex_87.hex_51.Def_RectangleTilingsOrdinaryRecodingRegistry
import Definitions.hex_fb.hex_1f.Def_RectangleTilingsCausalHoldingRoomCatalogue
import Definitions.hex_ed.hex_dc.Def_RectangleTilingsCausalOrdinaryArrayState
import Definitions.hex_19.hex_77.Def_RectangleTilingsActualOrdinaryBirthDriver
import Definitions.hex_e5.hex_40.Def_RectangleTilingsRealizedParkedWaitingCell
import Definitions.hex_19.hex_9e.Def_RectangleTilingsActualAttachedArrayState
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_d5.hex_28.Def_RectangleTilingsPrefixArrayStages
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_77.hex_ab.Def_RectangleTilingsEndpointArrayPlacement
import Definitions.hex_ed.hex_72.Def_RectangleTilingsBackwardEventUnaryParkingJoin
import Definitions.hex_52.hex_00.Def_RectangleTilingsArrayMovieReflection
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Theorems.hex_9d.hex_cc.Thm_ContinuousRectangleTilings_ProjectedArray_CausalHoldingRoomCatalogue_exists_birthPlacement

/-! Simultaneous movie stages in disjoint projected rooms. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

namespace ArrayBoundary

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
variable {base₁ base₂ : Finset (Site 3)} {height : ℕ}

private theorem positiveFootprint (p : ArrayCarrier P) (hScale : 0 < scale) :
    p.2 ∈ (arrayFootprint movie (⟨p.1, p.2, 0⟩ : Atom P) scale).finsetCells := by
  apply ((arrayFootprint movie (⟨p.1, p.2, 0⟩ : Atom P) scale).mem_finsetCells_iff _).mpr
  intro j
  change p.2 j ≤ p.2 j ∧ p.2 j < p.2 j + ((scale * (deleteAxisBox movie p.1.val j : ℕ) : ℕ) : ℤ)
  exact ⟨le_rfl, lt_add_of_pos_right _ (by exact_mod_cast Nat.mul_pos hScale (deleteAxisBox movie p.1.val j).pos)⟩

theorem disjointCarriers {A B : ArrayBoundary P movie scale}
    (hA : A.Fits base₁ height) (hB : B.Fits base₂ height)
    (hApart : Disjoint base₁ base₂) (hScale : 0 < scale) : Disjoint A.carriers B.carriers := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  have hm := positiveFootprint (movie := movie) p hScale
  exact Finset.disjoint_left.mp hApart ((hA p hp).2 hm) ((hB p hq).2 hm)



private theorem spatialUnion_atom_left {A B : ArrayBoundary P movie scale}
    (hA : A.Fits base₁ height) (hB : B.Fits base₂ height) (hApart : Disjoint base₁ base₂)
    {p : ArrayCarrier P} (hp : p ∈ A.carriers) : (A.spatialUnion B hA hB hApart).atom p = A.atom p := by
  simp only [atom, spatialUnion, if_pos hp]

private theorem spatialUnion_atom_right {A B : ArrayBoundary P movie scale}
    (hA : A.Fits base₁ height) (hB : B.Fits base₂ height) (hApart : Disjoint base₁ base₂)
    (hScale : 0 < scale) {p : ArrayCarrier P} (hp : p ∈ B.carriers) :
    (A.spatialUnion B hA hB hApart).atom p = B.atom p := by
  have hn : p ∉ A.carriers := fun ha => Finset.disjoint_left.mp (disjointCarriers hA hB hApart hScale) ha hp
  simp only [atom, spatialUnion, if_neg hn]

theorem spatialUnion_fits {A B : ArrayBoundary P movie scale}
    (hA : A.Fits base₁ height) (hB : B.Fits base₂ height) (hApart : Disjoint base₁ base₂)
    (hScale : 0 < scale) : (A.spatialUnion B hA hB hApart).Fits (base₁ ∪ base₂) height := by
  intro p hp
  change p ∈ A.carriers ∪ B.carriers at hp
  rcases Finset.mem_union.mp hp with hp | hp
  · have h := hA p hp
    change ((A.spatialUnion B hA hB hApart).atom p).height ≤ height ∧ _
    rw [spatialUnion_atom_left hA hB hApart hp]
    exact ⟨h.1, h.2.trans Finset.subset_union_left⟩
  · have h := hB p hp
    change ((A.spatialUnion B hA hB hApart).atom p).height ≤ height ∧ _
    rw [spatialUnion_atom_right hA hB hApart hScale hp]
    exact ⟨h.1, h.2.trans Finset.subset_union_right⟩

private theorem spatialUnion_regions {A B : ArrayBoundary P movie scale}
    (hA : A.Fits base₁ height) (hB : B.Fits base₂ height) (hApart : Disjoint base₁ base₂)
    (hScale : 0 < scale) (F : Atom P → Finset (Site 4)) :
    (A.spatialUnion B hA hB hApart).carriers.biUnion (fun p => F ((A.spatialUnion B hA hB hApart).atom p)) =
      A.carriers.biUnion (fun p => F (A.atom p)) ∪ B.carriers.biUnion (fun p => F (B.atom p)) := by
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨p, hp, hu⟩
    change p ∈ A.carriers ∪ B.carriers at hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact Or.inl ⟨p, hp, (spatialUnion_atom_left hA hB hApart hp) ▸ hu⟩
    · exact Or.inr ⟨p, hp, (spatialUnion_atom_right hA hB hApart hScale hp) ▸ hu⟩
  · rintro (⟨p, hp, hu⟩ | ⟨p, hp, hu⟩)
    · exact ⟨p, Finset.mem_union_left _ hp, (spatialUnion_atom_left hA hB hApart hp).symm ▸ hu⟩
    · exact ⟨p, Finset.mem_union_right _ hp, (spatialUnion_atom_right hA hB hApart hScale hp).symm ▸ hu⟩



theorem spatialUnion_above {A B : ArrayBoundary P movie scale}
    (hA : A.Fits base₁ height) (hB : B.Fits base₂ height) (hApart : Disjoint base₁ base₂)
    (hScale : 0 < scale) (start : ℤ) :
    (A.spatialUnion B hA hB hApart).above start height = A.above start height ∪ B.above start height :=
  spatialUnion_regions hA hB hApart hScale (fun a =>
    extrudedRegion movie (start + (a.height : ℤ)) (height - a.height) (arrayFootprint movie a scale).finsetCells)

end ArrayBoundary

namespace PositiveArrayStage

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
variable {base₁ base₂ : Finset (Site 3)} {start : ℤ} {height : ℕ}
variable {a b c d : ArrayBoundary P movie scale} {R S : Finset (Site 4)}



end PositiveArrayStage

end ContinuousRectangleTilings.ProjectedArray

end

/-! Read the positive parked-prefix wait into the exact physical and
bridge union of the actual movie. The opposite outside direction uses
the same stationary region and complementary array phases, with every
original key and footprint unchanged.
-/

set_option autoImplicit false
set_option maxHeartbeats 7000000
noncomputable section

namespace ContinuousRectangleTilings
open ProjectedArray
open scoped Classical

namespace ScheduledMovieRealization

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)



end ScheduledMovieRealization

namespace ProjectedArray.ArrayBoundary



theorem waitingDual_footprintSupport {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
    (A : ArrayBoundary P movie scale) (M : ℕ+) : (A.waitingDual M).footprintSupport = A.footprintSupport := rfl

end ProjectedArray.ArrayBoundary



end ContinuousRectangleTilings

end

/-! Read the machine endpoint placement from the checked ordinary birth. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags.ActualOrdinaryBirth

open ProjectedArray

variable {σ ι : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {B : HalfOpenLatticeBox 3} {V : EventInterval} {reverse : Bool} {events : ℕ}
    {compartments : MovieEndpointTag M events → HalfOpenLatticeBox 3} {event : Fin events}
    {mesh scale arrayGap width sourceBound arrayBound maxCuts reserve stationGuard : ℕ} {guard : ℤ}
    {physical : Finset (Site 4)} {stationary : Finset (Site 3)} {boxes : σ → HalfOpenLatticeBox 3}
    {exitKeys : Finset ι} {exitBoxes : ι → HalfOpenLatticeBox 3}
    (R : ActualOrdinaryBirth P M movie B V reverse compartments event mesh scale arrayGap width sourceBound
      arrayBound maxCuts reserve stationGuard guard physical stationary boxes exitKeys exitBoxes)



theorem exists_birthPlacement
    (hPeriod : (M : ℕ) ∣ V.width) :
    let A := if reverse then R.born.waitingDual M else R.born
    ∃ X : EndpointArrayPlacement compartments reverse arrayGap A,
      ∀ p ∈ A.carriers, (X.tag p).1 = some event := by
  have hFit : R.born.Fits B.finsetCells V.width := by
    simpa only [EventInterval.movieOriented_width] using R.positive.outputFits
  exact R.catalogue.exists_birthPlacement event reverse V R.cut R.owner R.height_at_cut hFit hPeriod

end ContinuousRectangleTilings.LiteralCohortTags.ActualOrdinaryBirth

end

/-! The cap arrays stay in their literal columns through the attached
ordinary birth. The positive birth tiling is reused with those columns now
owned by the two array boundaries. -/

set_option autoImplicit false
set_option maxHeartbeats 7500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.PositiveArrayStage

open scoped Classical

theorem carry_into_birth {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
    {base : Finset (Site 3)} {reserve : Finset (Site 4)} {start : ℤ} {height : ℕ}
    {held born : ArrayBoundary P movie scale}
    (S : PositiveArrayStage base (ArrayBoundary.empty P movie scale) born
      (reserve ∪ extrudedRegion movie start height held.footprintSupport) start height)
    (hScale : 0 < scale) (hFit : held.Fits held.footprintSupport height)
    (hBorn : born.Fits born.footprintSupport height)
    (hApart : Disjoint held.footprintSupport born.footprintSupport)
    (hIn : held.footprintSupport ⊆ base)
    (hReserve : Disjoint reserve (extrudedRegion movie start height held.footprintSupport)) :
    let next := held.spatialUnion born hFit hBorn hApart
    PositiveArrayStage base held next reserve start height := by
  intro next
  let E := extrudedRegion movie start height held.footprintSupport
  have hWhole : held.below start ∪ held.above start height = E :=
    held.below_union_above_eq_full_support start height (fun p hp => (hFit p hp).1)
  have hBelow : held.below start ⊆ E := Finset.subset_union_left.trans hWhole.le
  have hNext : next.above start height = held.above start height ∪ born.above start height :=
    ArrayBoundary.spatialUnion_above hFit hBorn hApart hScale start
  have hOld : (ArrayBoundary.empty P movie scale).below start = ∅ := by
    simp [ArrayBoundary.empty, ArrayBoundary.below, arrayInputPrefix]
  have hDis : Disjoint (reserve ∪ E) (born.above start height) := by
    simpa only [hOld, Finset.empty_union] using S.reserveDisjoint
  have hEnd : born.footprintSupport ⊆ base := Finset.biUnion_subset.mpr fun p hp => (S.outputFits p hp).2
  have hOldDis : Disjoint (held.below start) (held.above start height) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨q, hq, hy⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨_, hxTime, hx⟩ := (mem_extrudedRegion _ _ _ _ _).mp hx
    obtain ⟨hyTime, _, hy⟩ := (mem_extrudedRegion _ _ _ _ _).mp hy
    by_cases he : p = q
    · subst q
      exact (not_lt_of_ge hyTime) hxTime
    · exact Finset.disjoint_left.mp (held.disjoint hp hq he) hx hy
  refine ⟨fun p hp => ⟨(hFit p hp).1, (hFit p hp).2.trans hIn⟩, ?_,
    Finset.subset_union_left.trans S.reserveSubset, ?_, ?_, ?_⟩
  · intro p hp
    have h := ArrayBoundary.spatialUnion_fits hFit hBorn hApart hScale p hp
    exact ⟨h.1, h.2.trans (Finset.union_subset hIn hEnd)⟩
  · rw [hNext, Finset.disjoint_union_right]
    exact ⟨hOldDis, hDis.mono_left (hBelow.trans Finset.subset_union_right)⟩
  · rw [hNext, ← Finset.union_assoc, hWhole, Finset.disjoint_union_right]
    exact ⟨hReserve, hDis.mono_left Finset.subset_union_left⟩
  · rw [hNext, ← Finset.union_assoc (held.below start), hWhole, ← Finset.union_assoc]
    simpa only [hOld, Finset.empty_union] using S.positive

theorem reflectBirth_withActualCap {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
    {base : Finset (Site 3)} {reserve : Finset (Site 4)} {M : ℕ+}
    (V : EventInterval) (cap born : ArrayBoundary P movie scale) (hScale : 0 < scale)
    (hPeriod : (M : ℕ) ∣ V.width)
    (hCap : (cap.waitingDual M).Fits (cap.waitingDual M).footprintSupport V.width)
    (hBorn : born.Fits born.footprintSupport V.width)
    (hApart : Disjoint (cap.waitingDual M).footprintSupport born.footprintSupport)
    (hInside : (cap.waitingDual M).footprintSupport ⊆ base)
    (hClear : Disjoint (reflectRegion movie 0 reserve)
      (extrudedRegion movie (-V.upper) V.width (cap.waitingDual M).footprintSupport))
    (hStage : PositiveArrayStage base (ArrayBoundary.empty P movie scale) born
      (reflectRegion movie 0 reserve ∪ extrudedRegion movie (-V.upper) V.width (cap.waitingDual M).footprintSupport)
      (-V.upper) V.width) :
    let held := cap.waitingDual M
    let next := held.spatialUnion born hCap hBorn hApart
    let input := next.reflectHeight V.width
    let output := held.reflectHeight V.width
    PositiveArrayStage base input output reserve V.lower V.width ∧
      output.PhaseMatched M cap ∧ (input.waitingDual M).PhaseMatched M next := by
  intro held next input output
  have hBirth := hStage.carry_into_birth hScale hCap hBorn hApart hInside hClear
  have hOut : output.PhaseMatched M cap := by
    have hReflex : held.PhaseMatched M held := ⟨rfl, fun _ _ => Nat.ModEq.refl _⟩
    exact ArrayBoundary.phaseMatched_trans (hReflex.reflect_periodic_to_waitingDual M hBirth.inputFits hPeriod)
      (cap.waitingDual_twice_phase M)
  have hIn : (input.waitingDual M).PhaseMatched M next := by
    have hReflex : next.PhaseMatched M next := ⟨rfl, fun _ _ => Nat.ModEq.refl _⟩
    exact ArrayBoundary.phaseMatched_trans ((hReflex.reflect_periodic_to_waitingDual M hBirth.outputFits hPeriod).waitingDual M)
      (next.waitingDual_twice_phase M)
  have hTime : 0 - (-V.upper + (V.width : ℤ)) = V.lower := by have h := V.width_cast; omega
  refine ⟨?_, hOut, hIn⟩
  simpa only [hTime, reflectRegion_involutive] using hBirth.reflect 0

end ContinuousRectangleTilings.ProjectedArray.PositiveArrayStage

end

/-! Preserve the actual cap inventory and the first ordinary cohort
through the cap-adjacent birth and its reflected waiting representative. -/

set_option autoImplicit false
set_option maxHeartbeats 16500000
set_option maxRecDepth 13000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.CausalOrdinaryArrayState

open scoped Classical

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {M : ℕ+} {events : ℕ}
  {room : MovieEndpointTag M events → HalfOpenLatticeBox 3} {reverse : Bool}
  {mesh gap slotsPerBirth arraysPerSlot : ℕ} {cap held next : ArrayBoundary P movie scale} {k : ℕ}



end ContinuousRectangleTilings.ProjectedArray.CausalOrdinaryArrayState

namespace ContinuousRectangleTilings.LiteralCohortTags.ActualOrdinaryBirth

open ProjectedArray
open scoped Classical

theorem carries_first_cap_array_p2mProof_d3f34bbf3867 {σ ι : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {B : HalfOpenLatticeBox 3} {V : EventInterval} {events : ℕ}
    {room : MovieEndpointTag M events → HalfOpenLatticeBox 3} {event : Fin events}
    {mesh scale arrayGap width sourceBound arrayBound maxCuts reserve stationGuard : ℕ} {guard : ℤ}
    {native : Finset (Site 4)} {capLanes : Finset (Site 3)} {boxes : σ → HalfOpenLatticeBox 3}
    {exitKeys : Finset ι} {exitBoxes : ι → HalfOpenLatticeBox 3} (cap : ArrayBoundary P movie scale)
    (Q : ActualOrdinaryBirth P M movie B V true room event mesh scale arrayGap width sourceBound
      arrayBound maxCuts reserve stationGuard guard native (cap.footprintSupport ∪ capLanes) boxes exitKeys exitBoxes)
    (initial : CausalOrdinaryArrayState room true mesh arrayGap maxCuts arrayBound
      (cap.waitingDual M) 0 (cap.waitingDual M))
    (hIndex : event.val = 0) (hScale : 0 < scale) (hPeriod : (M : ℕ) ∣ V.width)
    (hWidth : (M : ℕ) ≤ V.width)
    (hRoom : Pairwise fun a b => (room a).SeparatedBy (room b) 1)
    (hArrayInside : cap.footprintSupport ⊆ B.finsetCells)
    (hApart : Disjoint cap.footprintSupport Q.born.footprintSupport)
    (runPorts : Finset (Site 4))
    (hRun : runPorts ⊆ native ∩ extrudedRegion movie V.lower V.width B.finsetCells)
    (hClear : Disjoint (reflectRegion movie 0
      ((native ∩ extrudedRegion movie V.lower V.width B.finsetCells) ∪
        ((Q.ports ∪ runPorts) ∪ extrudedRegion movie V.lower V.width capLanes)))
      (extrudedRegion movie (-V.upper) V.width (cap.waitingDual M).footprintSupport)) :
    let reserveCells := (native ∩ extrudedRegion movie V.lower V.width B.finsetCells) ∪
        ((Q.ports ∪ runPorts) ∪ extrudedRegion movie V.lower V.width capLanes)
    ∃ input output : ArrayBoundary P movie scale,
      PositiveArrayStage B.finsetCells input output reserveCells V.lower V.width ∧
      output.PhaseMatched M cap ∧
      input.carriers = cap.carriers ∪ Q.born.carriers ∧
      Nonempty (CausalOrdinaryArrayState room true mesh arrayGap maxCuts arrayBound
        (cap.waitingDual M) 1 (input.waitingDual M)) := by
  intro reserveCells
  let held := cap.waitingDual M
  have hHeldFoot : held.footprintSupport = cap.footprintSupport := cap.waitingDual_footprintSupport M
  have hFit : held.Fits held.footprintSupport V.width :=
    fun p hp => ⟨(Nat.sub_le _ _).trans hWidth,
      Finset.subset_biUnion_of_mem (fun q : ArrayCarrier P => (arrayFootprint movie (held.atom q) scale).finsetCells) hp⟩
  have hBorn : Q.born.Fits Q.born.footprintSupport V.width :=
    fun p hp => ⟨(Q.strict p hp).le,
      Finset.subset_biUnion_of_mem (fun q : ArrayCarrier P => (arrayFootprint movie (Q.born.atom q) scale).finsetCells) hp⟩
  have hDis : Disjoint held.footprintSupport Q.born.footprintSupport := by
    rw [hHeldFoot]
    exact hApart
  have hInside : held.footprintSupport ⊆ B.finsetCells := by
    rw [hHeldFoot]
    exact hArrayInside
  have hEnd : 0 - (V.lower + (V.width : ℤ)) = -V.upper := by
    have h := V.width_cast
    omega
  have hReflectUnion (a b : Finset (Site 4)) :
      reflectRegion movie 0 (a ∪ b) = reflectRegion movie 0 a ∪ reflectRegion movie 0 b := by
    ext u
    simp only [mem_reflectRegion, Finset.mem_union]
  have hReflectInter (a b : Finset (Site 4)) :
      reflectRegion movie 0 (a ∩ b) = reflectRegion movie 0 a ∩ reflectRegion movie 0 b := by
    ext u
    simp only [mem_reflectRegion, Finset.mem_inter]
  have hRunUnion : reserveCells = (native ∩ extrudedRegion movie V.lower V.width B.finsetCells) ∪
      (Q.ports ∪ extrudedRegion movie V.lower V.width capLanes) := by
    dsimp only [reserveCells]
    rw [show Q.ports ∪ runPorts ∪ extrudedRegion movie V.lower V.width capLanes =
      runPorts ∪ (Q.ports ∪ extrudedRegion movie V.lower V.width capLanes) by ac_rfl,
      ← Finset.union_assoc, Finset.union_eq_left.mpr hRun]
  have hPositive : PositiveArrayStage B.finsetCells (ArrayBoundary.empty P movie scale) Q.born
      (reflectRegion movie 0 reserveCells ∪ extrudedRegion movie (-V.upper) V.width held.footprintSupport)
      (-V.upper) V.width := by
    have hSources : Finset.univ.biUnion (fun p => (Q.sources.orientedParkingClip p).movieCells) =
        reflectRegion movie 0 Q.ports := by
      simpa only [Bool.not_true, Bool.false_eq_true, if_false] using Q.sources.orientedParkingClip_familyCover
    rw [hRunUnion, hReflectUnion, hReflectInter, hReflectUnion, reflectRegion_movie_extruded,
      reflectRegion_movie_extruded, hEnd, hHeldFoot, ← hSources]
    have hQ := Q.positive
    simp only [Bool.not_true, if_true, EventInterval.movieOriented_width] at hQ
    change PositiveArrayStage B.finsetCells (ArrayBoundary.empty P movie scale) Q.born
      ((reflectRegion movie 0 native ∩ extrudedRegion movie (-V.upper) V.width B.finsetCells) ∪
        extrudedRegion movie (-V.upper) V.width (cap.footprintSupport ∪ capLanes) ∪
        Finset.univ.biUnion (fun p => (Q.sources.orientedParkingClip p).movieCells)) (-V.upper) V.width at hQ
    have hUnion : extrudedRegion movie (-V.upper) V.width (cap.footprintSupport ∪ capLanes) =
        extrudedRegion movie (-V.upper) V.width cap.footprintSupport ∪
          extrudedRegion movie (-V.upper) V.width capLanes := by
      ext u
      simp only [mem_extrudedRegion, Finset.mem_union]
      tauto
    rw [hUnion] at hQ
    have hMask : (reflectRegion movie 0 native ∩ extrudedRegion movie (-V.upper) V.width B.finsetCells) ∪
        (extrudedRegion movie (-V.upper) V.width cap.footprintSupport ∪
          extrudedRegion movie (-V.upper) V.width capLanes) ∪
        Finset.univ.biUnion (fun p => (Q.sources.orientedParkingClip p).movieCells) =
        (reflectRegion movie 0 native ∩ extrudedRegion movie (-V.upper) V.width B.finsetCells) ∪
          (Finset.univ.biUnion (fun p => (Q.sources.orientedParkingClip p).movieCells) ∪
            extrudedRegion movie (-V.upper) V.width capLanes) ∪
          extrudedRegion movie (-V.upper) V.width cap.footprintSupport := by ac_rfl
    rw [← hMask]
    exact hQ
  obtain ⟨hStage, hOutput, hInput⟩ := PositiveArrayStage.reflectBirth_withActualCap V cap Q.born hScale hPeriod
    hFit hBorn hDis hInside hClear hPositive
  let next := held.spatialUnion Q.born hFit hBorn hDis
  have hBornTags : ∀ z : Q.catalogue.Slot, (Q.catalogue.owner z).1 = some event := by
    intro z
    rw [Q.owner]
    rfl
  obtain ⟨place, hPlace⟩ := Q.exists_birthPlacement hPeriod
  let state := initial.afterBirth (next := next) event hIndex Q.catalogue hBornTags Q.cut_count Q.local_count hRoom
    ⟨place, hPlace⟩ (ArrayBoundary.disjointCarriers hFit hBorn hDis hScale) rfl
    (fun p hp => by
      change Nat.ModEq M (if p ∈ held.carriers then held.height p else Q.born.height p) (held.height p)
      rw [if_pos hp])
    (fun p hp => by
      have hn := fun he => Finset.disjoint_left.mp (ArrayBoundary.disjointCarriers hFit hBorn hDis hScale) he hp
      change (if p ∈ held.carriers then held.height p else Q.born.height p) = Q.born.height p
      exact if_neg hn)
  exact ⟨next.reflectHeight V.width, held.reflectHeight V.width, hStage, hOutput, rfl,
    ⟨state.transfer (ArrayBoundary.phaseMatched_symm hInput)⟩⟩

end ContinuousRectangleTilings.LiteralCohortTags.ActualOrdinaryBirth

end

theorem solution : type_of% @ContinuousRectangleTilings.LiteralCohortTags.ActualOrdinaryBirth.carries_first_cap_array_p2mProof_d3f34bbf3867 := @ContinuousRectangleTilings.LiteralCohortTags.ActualOrdinaryBirth.carries_first_cap_array_p2mProof_d3f34bbf3867
