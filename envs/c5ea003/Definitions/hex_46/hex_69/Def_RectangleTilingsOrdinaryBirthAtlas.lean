-- Prove2me | Definitions.hex_46.hex_69.Def_RectangleTilingsOrdinaryBirthAtlas
-- name    : RectangleTilingsOrdinaryBirthAtlas
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:53:25.527476+00:00
-- url     : https://prove2.me/theorems/4669ad04-7591-5d97-8aa0-425b69ffe58f
-- title:
--   RectangleTilingsOrdinaryBirthAtlas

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
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Definitions.hex_07.hex_50.Def_RectangleTilingsEventStationaryGuardBox
import Definitions.hex_fb.hex_1f.Def_RectangleTilingsCausalHoldingRoomCatalogue
import Definitions.hex_38.hex_10.Def_RectangleTilingsFixedParkingBankAtlas
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_44.hex_de.Def_RectangleTilingsPhysicalArrayUpdates
import Definitions.hex_b4.hex_7b.Def_RectangleTilingsLiteralArrayTracks
import Definitions.hex_9e.hex_be.Def_RectangleTilingsPositiveMovieSlices
import Definitions.hex_33.hex_3e.Def_RectangleTilingsOrdinaryHeldStationaryRegistry
import Definitions.hex_86.hex_5d.Def_RectangleTilingsWallPhaseStationaryEnclosure
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_44.hex_51.Def_RectangleTilingsMachineRecodingTiming
import Definitions.hex_fc.hex_17.Def_RectangleTilingsTerminalStreamCharge
import Definitions.hex_b4.hex_68.Def_RectangleTilingsCollectorResidualAssembly
import Definitions.hex_6e.hex_da.Def_RectangleTilingsMixedEventWallRegistry
import Definitions.hex_0b.hex_b3.Def_RectangleTilingsWallPhaseAtlas
import Definitions.hex_70.hex_80.Def_RectangleTilingsSparsePaletteSeparation
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_91.hex_02.Def_RectangleTilingsRealizedScheduledEventReadback
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_0a.hex_09.Def_RectangleTilingsEventRunWallAtlas
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages

/-! Keep the positive held and bank boxes literally fixed in the ordinary event atlas. -/
set_option autoImplicit false
set_option maxHeartbeats 10000000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray RectilinearNetworkSkeleton
open scoped Classical

def OrdinaryStationaryAtlas.weakenWidth {σ : Type} {Q : Finset (Box 3)} {B : HalfOpenLatticeBox 3}
    {phase : Site 3} {mesh fat width newWidth : ℕ} {actual : σ → Finset (Site 3)} {long : σ → Fin 3}
    (X : OrdinaryStationaryAtlas Q B phase mesh fat width actual long) (h : width ≤ newWidth) :
    OrdinaryStationaryAtlas Q B phase mesh fat newWidth actual long :=
  { X with short := fun p j hn => (X.short p j hn).trans (Int.ofNat_le.mpr h) }

theorem WallEventAtlas.short_clippedGuard {σ : Type} {Q : Finset (Box 3)} {B : HalfOpenLatticeBox 3}
    {phase : Site 3} {mesh period fat reach width : ℕ} {A : WallPhaseAtlas B phase mesh period fat reach}
    {xs : σ → Finset (Site 3)} {long : σ → Fin 3} (X : WallEventAtlas Q A width xs long)
    (guard : ℕ) (p : σ) (j : Fin 3) (hj : j ≠ long p) :
    (paletteHalo (B.clippedGuard (X.box p) guard) 1).upper j -
      (paletteHalo (B.clippedGuard (X.box p) guard) 1).lower j ≤ ((width + 2 * guard : ℕ) : ℤ) := by
  have h := X.short p j hj
  have he := B.clippedGuard_under_expansion (X.box p) guard j
  change (X.box p).upper j + 1 - ((X.box p).lower j - 1) ≤ (width : ℤ) at h
  change (B.clippedGuard (X.box p) guard).upper j + 1 -
    ((B.clippedGuard (X.box p) guard).lower j - 1) ≤ ((width + 2 * guard : ℕ) : ℤ)
  push_cast
  omega

theorem OrdinaryStationaryAtlas.append_birthHistory
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {scale : ℕ}
    {σ τ κ : Type} [Fintype σ] [Fintype τ] {B : HalfOpenLatticeBox 3} {phase : Site 3}
    {mesh fat storedWidth bankWidth : ℕ} {stored : ArrayBoundary P movie scale}
    (clipIndex : Finset κ) (clip : κ → PeriodicMovieClip M movie) (address : κ → τ)
    (actual : τ → Option (PeriodicMovieClip M movie))
    (xs : σ → Finset (Site 3)) (long : σ → Fin 3) (normal : τ → Fin 3)
    (S : OrdinaryStationaryAtlas (deleteAxisPalette P movie) B phase mesh fat storedWidth xs long)
    (K : OrdinaryStationaryAtlas (deleteAxisPalette P movie) B phase mesh fat bankWidth
      (fun p => PreselectedTransverseLanes.occupiedFootprint (actual p)) normal)
    (hStored : (Finset.univ.biUnion xs) = stored.footprintSupport)
    (hParked : Finset.univ.biUnion (fun p => PreselectedTransverseLanes.occupiedFootprint (actual p)) =
      clipIndex.biUnion (fun p => (clip p).footprint.finsetCells))
    (hAddress : ∀ p ∈ clipIndex, actual (address p) = some (clip p))
    (hInjective : (clipIndex : Set κ).InjOn address)
    (hCross : ∀ s p, (S.box s).SeparatedBy (K.box p) 1) :
    ∃ H : OrdinaryStationaryAtlas (deleteAxisPalette P movie) B phase mesh fat (max storedWidth bankWidth)
      (Sum.elim xs (fun p => PreselectedTransverseLanes.occupiedFootprint (actual p))) (Sum.elim long normal),
      (∀ p, H.box (.inl p) = S.box p) ∧ (∀ p, H.box (.inr p) = K.box p) ∧
      Finset.univ.biUnion (Sum.elim xs (fun p => PreselectedTransverseLanes.occupiedFootprint (actual p))) =
        stored.footprintSupport ∪ clipIndex.biUnion (fun p => (clip p).footprint.finsetCells) ∧
      Disjoint stored.footprintSupport (clipIndex.biUnion (fun p => (clip p).footprint.finsetCells)) ∧
      (clipIndex : Set κ).PairwiseDisjoint (fun p => (clip p).footprint.finsetCells) := by
  let H := (S.weakenWidth (le_max_left _ _)).append (K.weakenWidth (le_max_right _ _)) hCross
  have hLane (p : κ) (hp : p ∈ clipIndex) : (clip p).footprint.finsetCells ⊆ (K.box (address p)).finsetCells := by
    have h := K.contains (address p)
    rwa [hAddress p hp] at h
  refine ⟨H, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩
  · rw [OrdinaryStationaryAtlas.appendedMask, hStored, hParked]
  · apply Finset.disjoint_left.mpr
    intro u hs hp
    obtain ⟨s, _, hs⟩ := Finset.mem_biUnion.mp (hStored.symm ▸ hs)
    obtain ⟨p, hKey, hp⟩ := Finset.mem_biUnion.mp hp
    exact Finset.disjoint_left.mp ((hCross s (address p)).disjoint_finsetCells (by norm_num))
      (S.contains s hs) (hLane p hKey hp)
  · intro p hp q hq hn
    exact ((K.separated (fun he => hn (hInjective hp hq he))).disjoint_finsetCells (by norm_num)).mono
      (hLane p hp) (hLane q hq)



theorem exists_ordinaryBirthAtlas_three
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
      {ι η : Type} [DecidableEq ι] [Fintype η] {A : HalfOpenLatticeBox 4} {I : Finset ι}
      {original : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie}
      {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
      {S : ScheduledDirectionalMovie P A I original movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}
      (W : ScheduledMovieRealization S) (C : Finset (PhysicalMovieEvent ι))
      (sub : EventInterval) (_hSub : (S.band C).lower ≤ sub.lower ∧ sub.upper ≤ (S.band C).upper)
      (held : η → Finset (Site 3)) (heldAxis : η → Fin 3)
      (physicalMinimum physicalClearance mesh fat reach nativeGap heldWidth : ℕ),
    let B := projectedLatticeBox A movie
    let Q := deleteAxisPalette P movie
    let run := ↥(W.eventAssignedRuns C)
    let ordinary := regularPhysicalMovieBandInventory I original movie kind sub
    let grow := max (4 * mesh) (reach + 2 * mesh)
    let short := max heldWidth (W.expansion + 2 * grow + 2)
    let rawRun (p : run) := W.eventRunBase p.val
    ∀ H : OrdinaryStationaryAtlas Q B 0 mesh fat heldWidth held heldAxis,
    minimum ≤ physicalMinimum → minimum ≤ mesh → fat ≤ mesh → (M : ℕ) ∣ mesh →
    fat ≤ reach → 2 * fat + (M : ℕ) ≤ mesh →
    W.expansion + minimum ≤ reach →
    (∀ j, 2 * (reach : ℤ) + 4 * (mesh : ℤ) + (fat : ℤ) ≤ B.upper j - B.lower j) →
    (∀ j, (W.expansion : ℤ) + 2 * (grow : ℤ) < B.upper j - B.lower j) →
    max minimum (4 * mesh) + W.expansion ≤ physicalClearance →
    (S.band C).width + bottom + top ≤ physicalClearance →
    1 + grow + grow + W.expansion + W.expansion ≤ physicalClearance →
    nativeGap + grow + W.expansion ≤ physicalClearance →
    (∀ p ∈ I, DirectionalHoleAdmissible A (original p) movie M physicalMinimum maxWidth physicalClearance (kind p)) →
    ((I : Set ι).Pairwise fun p q => (original p).SeparatedBy (original q) (physicalClearance : ℤ)) →
    (∀ p : run, ∀ q, (rawRun p).SeparatedBy (H.box q) (1 + (grow : ℤ))) →
    (∀ v ∈ ordinary, ∀ p, (projectedLatticeBox (original v) movie).SeparatedBy (H.box p) (nativeGap : ℤ)) →
    0 < nativeGap →
    let station := Sum.elim (fun p : run => (rawRun p).finsetCells) held
    ∃ atlas : WallPhaseAtlas B 0 mesh M fat reach,
    ∃ runNormal : run → Fin 3,
    ∃ X : WallEventAtlas Q atlas short station (Sum.elim runNormal heldAxis),
      (∀ p, X.box (.inr p) = H.box p) ∧
      (∀ v ∈ ordinary, ∀ p, (projectedLatticeBox (original v) movie).SeparatedBy (X.box p) (nativeGap : ℤ)) ∧
      Fintype.card (run ⊕ η) ≤ I.card + Fintype.card η ∧
      Finset.univ.biUnion station = W.eventRunStationary C ∪ Finset.univ.biUnion held ∧
      Finset.univ.biUnion held ⊆ B.finsetCells \
        ((ordinary.biUnion fun v => (projectedLatticeBox (original v) movie).finsetCells) ∪ W.eventRunStationary C) := by
  obtain ⟨minimum, hMin, buildRun⟩ := hP.exists_eventRunWallAtlas_three movie
  refine ⟨minimum, hMin, ?_⟩
  intro M hM ι η _ _ A I original kind bottom top length gap countBound maxWidth oldExpansion oldA oldK
    S W C sub hSub held heldAxis physicalMinimum physicalClearance mesh fat reach nativeGap heldWidth
    B Q run ordinary grow short rawRun H hMinimum hMesh hFat hPeriod hReach hSizes hReachMin hAmbient hWide
    hPhys hBand hPair hNative hGeom hSep hRunHeld hOrdHeld hNativePos station
  have hMeshPos := hMin.trans_le hMesh
  obtain ⟨atlas⟩ := exists_wallPhaseAtlas B 0 mesh M fat reach hMeshPos M.pos hSizes hReach hAmbient
  obtain ⟨own, E, hE, hECut, hEStep, hEShort, hEPair, hNativeRun, hETile⟩ := buildRun M hM W C sub hSub
    physicalMinimum maxWidth physicalClearance mesh fat reach nativeGap atlas hMinimum hMesh hFat hPeriod
    hReachMin hPhys hBand hPair hNative hWide hGeom hSep
  have hRawPos (p : run) (j : Fin 3) : (rawRun p).lower j < (rawRun p).upper j := by
    have hGeomP := hGeom p.val.val p.val.property.1
    have hIn := ((W.runFootprint p.val).geometry.contains_hole (movie.succAbove j))
    have hSize := hGeomP.minimum_width (movie.succAbove j)
    have hSmall := (Int.natCast_pos.mpr (hMin.trans_le hMinimum)).trans_le hSize
    change _ ≤ (original p.val.val).lower (movie.succAbove j) ∧
      (original p.val.val).lower (movie.succAbove j) ≤ (original p.val.val).upper (movie.succAbove j) ∧ _ at hIn
    change (W.runFootprint p.val).reserve.lower (movie.succAbove j) < (W.runFootprint p.val).reserve.upper (movie.succAbove j)
    omega
  have hER (p : run) (j : Fin 3) (hj : j ≠ own p) :
      (paletteHalo (E p) 1).upper j - (paletteHalo (E p) 1).lower j ≤ ((W.expansion + 2 * grow + 2 : ℕ) : ℤ) := by
    push_cast
    exact hEShort p j hj
  let X₀ := WallEventAtlas.of_enclosures (A := atlas) rawRun E own hRawPos hE hECut hER hEPair hETile
  let X := X₀.with_width short (le_max_right _ _)
  let Y₀ : WallEventAtlas Q atlas heldWidth held heldAxis := WallEventAtlas.of_regular H
  let Y := Y₀.with_width short (le_max_left _ _)
  have hCross (p : run) (q : η) : (X.box p).SeparatedBy (Y.box q) 1 := by
    have hZero (j : Fin 3) : (H.box q).lower j - (Y.box q).lower j ≤ (0 : ℤ) ∧
        (Y.box q).upper j - (H.box q).upper j ≤ (0 : ℤ) := by
      change (H.box q).lower j - (H.box q).lower j ≤ (0 : ℤ) ∧ (H.box q).upper j - (H.box q).upper j ≤ (0 : ℤ)
      simp
    apply HalfOpenLatticeBox.SeparatedBy.of_bounded_expansions _ (hEStep p) hZero
    simpa only [add_zero] using hRunHeld p q
  let all := X.append Y hCross
  have hAll (v : ι) (hv : v ∈ ordinary) (p : run ⊕ η) :
      (projectedLatticeBox (original v) movie).SeparatedBy (all.box p) (nativeGap : ℤ) :=
    p.casesOn (hNativeRun ⟨v, hv⟩) (hOrdHeld v hv)
  have hCard : Fintype.card (run ⊕ η) ≤ I.card + Fintype.card η := by
    rw [Fintype.card_sum, Fintype.card_coe]
    exact Nat.add_le_add_right (W.eventAssignedRuns_card_le C) _
  have hOne : (1 : ℤ) ≤ (nativeGap : ℤ) := Int.ofNat_le.mpr hNativePos
  have hUnion : Finset.univ.biUnion station = W.eventRunStationary C ∪ Finset.univ.biUnion held := by
    rw [← W.eventAssignedRuns_masks C]
    exact OrdinaryStationaryAtlas.appendedMask
  have hBase : Finset.univ.biUnion held ⊆ B.finsetCells \
      ((ordinary.biUnion fun v => (projectedLatticeBox (original v) movie).finsetCells) ∪ W.eventRunStationary C) := by
    rw [← W.eventAssignedRuns_masks C]
    intro x hx
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hx
    have hP := H.contains p hp
    refine Finset.mem_sdiff.mpr ⟨(H.nested p).finsetCells_subset hP, ?_⟩
    intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨v, hv, hx⟩ := Finset.mem_biUnion.mp h
      exact Finset.disjoint_left.mp ((hOrdHeld v hv p).disjoint_finsetCells (by omega)) hx hP
    · obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp h
      exact Finset.disjoint_left.mp ((hCross q p).disjoint_finsetCells (by norm_num)) (X.contains q hq) hP
  exact ⟨atlas, own, all, fun _ => rfl, hAll, hCard, hUnion, hBase⟩

end ContinuousRectangleTilings.LiteralCohortTags


