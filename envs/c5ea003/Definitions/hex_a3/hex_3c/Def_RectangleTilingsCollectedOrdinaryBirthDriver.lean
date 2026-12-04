-- Prove2me | Definitions.hex_a3.hex_3c.Def_RectangleTilingsCollectedOrdinaryBirthDriver
-- name    : RectangleTilingsCollectedOrdinaryBirthDriver
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T13:02:15.22534+00:00
-- url     : https://prove2.me/theorems/a33cc1bc-7cb1-51a3-9234-05c345bd3de3
-- title:
--   RectangleTilingsCollectedOrdinaryBirthDriver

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
import Definitions.hex_19.hex_77.Def_RectangleTilingsActualOrdinaryBirthDriver
import Definitions.hex_0b.hex_b3.Def_RectangleTilingsWallPhaseAtlas
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_44.hex_4e.Def_RectangleTilingsShoulderedScheduledOrdinaryWallEvent
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_91.hex_02.Def_RectangleTilingsRealizedScheduledEventReadback
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_81.hex_0e.Def_RectangleTilingsOrdinarySourcePlanner
import Definitions.hex_69.hex_b2.Def_RectangleTilingsOrdinaryScalarPlanner
import Definitions.hex_33.hex_3e.Def_RectangleTilingsOrdinaryHeldStationaryRegistry
import Definitions.hex_46.hex_69.Def_RectangleTilingsOrdinaryBirthAtlas
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_6e.hex_da.Def_RectangleTilingsMixedEventWallRegistry
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_38.hex_10.Def_RectangleTilingsFixedParkingBankAtlas
import Definitions.hex_0a.hex_09.Def_RectangleTilingsEventRunWallAtlas
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_88.hex_c6.Def_RectangleTilingsCohortPhysicalOverlay
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Build the ordinary inward birth with the literal stored and parked history. -/
set_option autoImplicit false
set_option maxHeartbeats 17500000
set_option maxRecDepth 21000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray RectilinearNetworkSkeleton
open scoped Classical

namespace OrdinaryLateScalars

variable {M : ℕ+} {E : OrdinaryScalarInputs M}
  {qFat qClear requestedArrayGap stationaryMinimum stationaryGuard : ℕ}
  (L : OrdinaryLateScalars E qFat qClear requestedArrayGap stationaryMinimum stationaryGuard)

def registryReach (registryMinimum expansion : ℕ) : ℕ :=
  max L.chartFat (expansion + registryMinimum)

def registryGrowth (registryMinimum expansion : ℕ) : ℕ :=
  max (4 * L.mesh) (L.registryReach registryMinimum expansion + 2 * L.mesh)

def registryStationaryWidth (registryMinimum expansion storedWidth bankWidth : ℕ) : ℕ :=
  max (max storedWidth bankWidth) (expansion + 2 * L.registryGrowth registryMinimum expansion + 2) +
    2 * stationaryGuard

def registryPhysicalClearance
    (registryMinimum expansion storedWidth bankWidth maxWidth stationaryBound bandWidth bottom top : ℕ) : ℕ :=
  let grow := L.registryGrowth registryMinimum expansion
  let width := L.registryStationaryWidth registryMinimum expansion storedWidth bankWidth
  L.physicalClearanceFloor maxWidth width stationaryBound bandWidth +
    (max registryMinimum (4 * L.mesh) + expansion) + (bandWidth + bottom + top) +
    (1 + grow + grow + expansion + expansion) +
    (L.physicalNativeGap maxWidth width stationaryBound + grow + expansion)

def registryAmbientWidth
    (registryMinimum expansion storedWidth bankWidth maxWidth stationaryBound : ℕ) : ℕ :=
  let reach := L.registryReach registryMinimum expansion
  let grow := L.registryGrowth registryMinimum expansion
  let width := L.registryStationaryWidth registryMinimum expansion storedWidth bankWidth
  L.ambientWidthFloor maxWidth width stationaryBound + (2 * reach + 4 * L.mesh + L.chartFat) +
    (expansion + 2 * grow + 1)

theorem registry_bounds (B : HalfOpenLatticeBox 3)
    (registryMinimum expansion storedWidth bankWidth maxWidth stationaryBound bandWidth bottom top G : ℕ)
    (hG : L.registryPhysicalClearance registryMinimum expansion storedWidth bankWidth maxWidth stationaryBound
      bandWidth bottom top ≤ G)
    (hB : ∀ j, (L.registryAmbientWidth registryMinimum expansion storedWidth bankWidth maxWidth stationaryBound : ℤ)
      ≤ B.upper j - B.lower j) :
    let reach := L.registryReach registryMinimum expansion
    let grow := L.registryGrowth registryMinimum expansion
    let width := L.registryStationaryWidth registryMinimum expansion storedWidth bankWidth
    L.chartFat ≤ reach ∧ expansion + registryMinimum ≤ reach ∧
    (∀ j, 2 * (reach : ℤ) + 4 * (L.mesh : ℤ) + (L.chartFat : ℤ) ≤ B.upper j - B.lower j) ∧
    (∀ j, (expansion : ℤ) + 2 * (grow : ℤ) < B.upper j - B.lower j) ∧
    max registryMinimum (4 * L.mesh) + expansion ≤ G ∧
    bandWidth + bottom + top ≤ G ∧ 1 + grow + grow + expansion + expansion ≤ G ∧
    L.physicalNativeGap maxWidth width stationaryBound + grow + expansion ≤ G ∧
    L.physicalClearanceFloor maxWidth width stationaryBound bandWidth ≤ G ∧
    (∀ j, (L.ambientWidthFloor maxWidth width stationaryBound : ℤ) ≤ B.upper j - B.lower j) := by
  intro reach grow width
  change L.physicalClearanceFloor maxWidth width stationaryBound bandWidth +
    (max registryMinimum (4 * L.mesh) + expansion) + (bandWidth + bottom + top) +
    (1 + grow + grow + expansion + expansion) +
    (L.physicalNativeGap maxWidth width stationaryBound + grow + expansion) ≤ G at hG
  have hn := Int.natCast_nonneg (L.ambientWidthFloor maxWidth width stationaryBound)
  have hm := Int.natCast_nonneg L.mesh
  have hf := Int.natCast_nonneg L.chartFat
  have hr := Int.natCast_nonneg reach
  have hg := Int.natCast_nonneg grow
  have hs := Int.natCast_nonneg expansion
  have hAmbient (j : Fin 3) :
      (L.ambientWidthFloor maxWidth width stationaryBound : ℤ) +
        (2 * (reach : ℤ) + 4 * (L.mesh : ℤ) + L.chartFat) + ((expansion : ℤ) + 2 * (grow : ℤ) + 1)
          ≤ B.upper j - B.lower j := by
    simpa only [registryAmbientWidth, reach, grow, width, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hB j
  exact ⟨le_max_left _ _, le_max_right _ _, fun j => by have h := hAmbient j; omega,
    fun j => by have h := hAmbient j; omega, by omega, by omega, by omega, by omega, by omega,
    fun j => by have h := hAmbient j; omega⟩

end OrdinaryLateScalars

theorem exists_actualOrdinaryBirthDriver_four {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ registryMinimum : ℕ, 0 < registryMinimum ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (E : OrdinaryScalarInputs M) (qFat qClear requestedArrayGap stationaryMinimum stationaryGuard : ℕ)
    (L : OrdinaryLateScalars E qFat qClear requestedArrayGap stationaryMinimum stationaryGuard)
    (phase : OrdinarySourcePhase M) (width bound stationaryBound : ℕ)
    (compile : ShoulderedScheduledEventAtScalars P movie M width E.minimum phase.lower phase.upper E.aperture E.guard
      E.sourceRadius E.collarCutoff E.need E.period E.reserve E.scale E.nativeK E.nativeFat E.periodicFat
      E.receiverK E.receiverAperture E.pad E.fineT E.maxPorts stationaryBound E.arrayBound E.regularFat
      E.regularClear L.packetGap L.receiverDepth L.chartFat E.nativeGap E.nativeDepth bound),
      ∀ {ι σ τ κ ζ : Type} [DecidableEq ι] [Fintype σ] [Fintype τ]
        (ambient : HalfOpenLatticeBox 4) (I : Finset ι) (original : ι → HalfOpenLatticeBox 4)
        (kind : ι → DirectionalHoleKind movie)
        (bottomGap topGap length gap countBound maxWidth oldExpansion oldA oldK : ℕ)
        (schedule : ScheduledDirectionalMovie P ambient I original movie M kind bottomGap topGap length gap countBound
          maxWidth oldExpansion oldA oldK)
        (realized : ScheduledMovieRealization schedule)
        (C₀ : Finset (PhysicalMovieEvent ι)) (_hC₀ : C₀ ∈ schedule.ordered)
        (sub : EventInterval) (_hSub : (schedule.band C₀).lower ≤ sub.lower ∧ sub.upper ≤ (schedule.band C₀).upper)
        (_hSubPos : sub.lower < sub.upper) (reverse : Bool)
        (bandWidth physicalClearance : ℕ)
        (_hGeom : ∀ i ∈ I, DirectionalHoleAdmissible ambient (original i) movie M E.physicalMinimum
          maxWidth physicalClearance (kind i))
        (_hSeparated : (I : Set ι).Pairwise fun p q => (original p).SeparatedBy (original q) (physicalClearance : ℤ))
        (_hGlobal : finiteRegionCharge P (ambient.finsetCells \ realized.rawPhysical) = 0)
        (held : ArrayBoundary P movie E.scale) (clipIndex : Finset κ) (clips : κ → PeriodicMovieClip M movie)
        (storedActual : σ → Finset (Site 3)) (storedNormal : σ → Fin 3)
        (occupied : τ → Option (PeriodicMovieClip M movie)) (bankNormal : τ → Fin 3)
        (address : κ → τ)
        (storedWidth bankWidth reach roomMargin : ℕ)
        {events side gWidth gDepth gMargin outerMargin gGuard : ℕ}
        (J : Finset ζ) (obs : ζ → HalfOpenLatticeBox 3)
        (grid : SharedMovieEndpointGrid M events (projectedLatticeBox ambient movie) J obs
          side gWidth gDepth gMargin outerMargin gGuard)
        (event : Fin events),
      let reserve := E.reserve
      let arrayGap := L.arrayGap
      let mesh := L.mesh
      let B := projectedLatticeBox ambient movie
      let start := sub.lower
      let height := sub.width
      let topCut := start + (height : ℤ)
      let center := sub.lower + sub.upper
      let len (p : ι) := ((original p).upper movie - (original p).lower movie).toNat
      let level (p : ι) := if reverse then center - ((original p).lower movie + (len p : ℤ)) else (original p).lower movie
      let ordinary := regularPhysicalMovieBandInventory I original movie kind sub
      let raw (p : ι) := projectedLatticeBox (original p) movie
      let run := ↥(realized.eventAssignedRuns C₀)
      let rawRun (p : run) := realized.eventRunBase p.val
      let bankActual := fun p => PreselectedTransverseLanes.occupiedFootprint (occupied p)
      let Q := deleteAxisPalette P movie
      let grow := max (4 * mesh) (reach + 2 * mesh)
      let heldWidth := max storedWidth bankWidth
      let short := max heldWidth (realized.expansion + 2 * grow + 2)
      let stationaryWidth := short + 2 * stationaryGuard
      let nativeGap := L.physicalNativeGap maxWidth stationaryWidth stationaryBound
      let lanes := clipIndex.biUnion (fun p => (clips p).footprint.finsetCells)
      let T := Cut ordinary level len start topCut
      ∀ (storedAtlas : OrdinaryStationaryAtlas Q B 0 mesh L.chartFat storedWidth storedActual storedNormal)
        (bankAtlas : OrdinaryStationaryAtlas Q B 0 mesh L.chartFat bankWidth bankActual bankNormal),
      (∀ p q, (storedAtlas.box p).SeparatedBy (bankAtlas.box q) 1) →
      Finset.univ.biUnion storedActual = held.footprintSupport →
      Finset.univ.biUnion bankActual = lanes →
      (∀ p ∈ clipIndex, occupied (address p) = some (clips p)) →
      (clipIndex : Set κ).InjOn address →
      I.card ≤ E.maxPorts → I.card + Fintype.card σ + Fintype.card τ ≤ stationaryBound →
      (M : ℕ) ∣ height →
      registryMinimum ≤ E.physicalMinimum → registryMinimum ≤ mesh → L.chartFat ≤ reach →
      realized.expansion + registryMinimum ≤ reach →
      (∀ j, 2 * (reach : ℤ) + 4 * (mesh : ℤ) + (L.chartFat : ℤ) ≤ B.upper j - B.lower j) →
      (∀ j, (realized.expansion : ℤ) + 2 * (grow : ℤ) < B.upper j - B.lower j) →
      max registryMinimum (4 * mesh) + realized.expansion ≤ physicalClearance →
      (schedule.band C₀).width + bottomGap + topGap ≤ physicalClearance →
      1 + grow + grow + realized.expansion + realized.expansion ≤ physicalClearance →
      nativeGap + grow + realized.expansion ≤ physicalClearance →
      (∀ (p : run) s, (rawRun p).SeparatedBy (storedAtlas.box s) (1 + (grow : ℤ))) →
      (∀ (p : run) s, (rawRun p).SeparatedBy (bankAtlas.box s) (1 + (grow : ℤ))) →
      (∀ v ∈ ordinary, ∀ s, (raw v).SeparatedBy (storedAtlas.box s) (nativeGap : ℤ)) →
      (∀ v ∈ ordinary, ∀ s, (raw v).SeparatedBy (bankAtlas.box s) (nativeGap : ℤ)) →
      sub.upper - sub.lower ≤ (bandWidth : ℤ) →
      L.physicalClearanceFloor maxWidth stationaryWidth stationaryBound bandWidth ≤ physicalClearance →
      (∀ j, (L.ambientWidthFloor maxWidth stationaryWidth stationaryBound : ℤ) ≤ B.upper j - B.lower j) →
      L.inset ≤ (outerMargin : ℤ) → L.roomWidth maxWidth stationaryWidth stationaryBound roomMargin ≤ side →
      (∀ z : T, start + (max phase.lower E.minimum : ℕ) ≤ z.val ∧ z.val + (phase.upper : ℤ) ≤ topCut) →
      ∃ boxes : (run ⊕ (σ ⊕ τ)) → HalfOpenLatticeBox 3,
      ∃ birth : ActualOrdinaryBirth P M movie B sub reverse grid.room event mesh E.scale arrayGap width
        (4 * E.maxPorts * max (2 * bound) 2) E.arrayBound (2 * E.maxPorts) reserve stationaryGuard E.guard
        realized.wrappedPhysical (held.footprintSupport ∪ lanes) boxes
        (parkedBandPorts ordinary start height level len) raw,
        (∀ p : σ, boxes (.inr (.inl p)) = storedAtlas.box p) ∧
        (∀ p : τ, boxes (.inr (.inr p)) = bankAtlas.box p) ∧
        (∀ p q, (birth.sources.footprint p).SeparatedBy (bankAtlas.box q) (stationaryGuard : ℤ)) ∧
        (∀ p q, (birth.sources.footprint p).SeparatedBy (storedAtlas.box q) (stationaryGuard : ℤ)) ∧
        (∀ p (q : run), (birth.sources.footprint p).SeparatedBy (rawRun q) (stationaryGuard : ℤ)) := by
  obtain ⟨registryMinimum, hMin, makeAtlas⟩ := exists_ordinaryBirthAtlas_three hP movie
  refine ⟨registryMinimum, hMin, ?_⟩
  intro M hM E qFat qClear requestedArrayGap stationaryMinimum stationaryGuard L phase width bound stationaryBound compile
    ι σ τ κ ζ _ _ _ ambient I original kind bottomGap topGap length gap countBound maxWidth oldExpansion oldA oldK
    schedule realized C₀ hC₀ sub hSub hSubPos reverse bandWidth physicalClearance hGeom hSeparated hGlobal
    held clipIndex clips storedActual storedNormal occupied bankNormal address storedWidth bankWidth reach roomMargin
    events side gWidth gDepth gMargin outerMargin gGuard J obs grid event
    reserve arrayGap mesh B start height topCut center len level ordinary raw run rawRun bankActual Q grow heldWidth short
    stationaryWidth nativeGap lanes T storedAtlas bankAtlas hCross hStored hParked hAddress hInjective hMax hCardBound
    hClock hMinPhysical hMinMesh hReach hWideReach hAtlasWidth hRawWidth hPhysical hBandPhys hRunPair hNativeRun
    hRawStored hRawBank hOrdStored hOrdBank hBand hClear hAmbient hGridInset hGridWidth hCut
  obtain ⟨H, hHStored, hHBank, hHeldMask, hHeldPair, hClipPair⟩ :=
    OrdinaryStationaryAtlas.append_birthHistory clipIndex clips address occupied storedActual storedNormal bankNormal
      storedAtlas bankAtlas hStored hParked hAddress hInjective hCross
  have hRunHeld (p : run) (q : σ ⊕ τ) : (rawRun p).SeparatedBy (H.box q) (1 + (grow : ℤ)) := by
    cases q with
    | inl q => rw [hHStored]; exact hRawStored p q
    | inr q => rw [hHBank]; exact hRawBank p q
  have hOrdHeld (v : ι) (hv : v ∈ ordinary) (q : σ ⊕ τ) : (raw v).SeparatedBy (H.box q) (nativeGap : ℤ) := by
    cases q with
    | inl q => rw [hHStored]; exact hOrdStored v hv q
    | inr q => rw [hHBank]; exact hOrdBank v hv q
  have hMeshSmall : L.chartFat ≤ mesh := L.hMeshChart
  have hGapPos : 0 < nativeGap := by dsimp only [nativeGap, OrdinaryLateScalars.physicalNativeGap]; omega
  obtain ⟨atlas, runNormal, X, hXHeld, hXNative, hXCount, hMask, hXBase⟩ :=
    makeAtlas M hM realized C₀ sub hSub _ _ E.physicalMinimum physicalClearance mesh L.chartFat reach nativeGap
      heldWidth H hMinPhysical hMinMesh hMeshSmall L.hMeshM hReach L.hMeshWall hWideReach hAtlasWidth hRawWidth
      hPhysical hBandPhys hRunPair hNativeRun hGeom hSeparated hRunHeld hOrdHeld hGapPos
  have hCount : Fintype.card (run ⊕ (σ ⊕ τ)) ≤ stationaryBound :=
    hXCount.trans (by simpa only [Fintype.card_sum, Nat.add_assoc] using hCardBound)
  have hRegistry : Finset.univ.biUnion (Sum.elim (fun p : run => (rawRun p).finsetCells)
      (Sum.elim storedActual bankActual)) = realized.eventRunStationary C₀ ∪ (held.footprintSupport ∪ lanes) := by
    rw [← hHeldMask]
    exact hMask
  have hHeldInside : held.footprintSupport ∪ lanes ⊆ B.finsetCells \
      ((parkedBandPorts ordinary start height level len).biUnion (fun p => (raw p).finsetCells) ∪
        realized.eventRunStationary C₀) := by
    rw [← hHeldMask]
    apply hXBase.trans
    apply Finset.sdiff_subset_sdiff Finset.Subset.rfl
    apply Finset.union_subset_union _ Finset.Subset.rfl
    intro x hx
    obtain ⟨p, hp, hxp⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨p, (Finset.mem_filter.mp hp).1, hxp⟩
  obtain ⟨birth⟩ := L.compile_inwardBirth_inSharedRooms_four phase width bound stationaryBound compile
    ambient I original kind bottomGap topGap length gap countBound maxWidth oldExpansion oldA oldK
    schedule realized C₀ hC₀ sub hSub hSubPos reverse bandWidth physicalClearance hGeom hSeparated hGlobal
    held clipIndex clips X.box (Sum.elim (fun p : run => (rawRun p).finsetCells) (Sum.elim storedActual bankActual))
    (Sum.elim runNormal (Sum.elim storedNormal bankNormal)) stationaryWidth roomMargin J obs grid event
    hMax hCount hRegistry hClipPair hHeldPair hHeldInside hClock
    hBand hClear hAmbient hGridInset hGridWidth X.contains X.nested
    (fun v p => hXNative v.val v.property p) (X.short_clippedGuard stationaryGuard)
    hCut (X.stationCuts hMeshSmall) X.positive X.nonspanning X.separated X.tiling
  have hFixedStored (p : σ) : X.box (.inr (.inl p)) = storedAtlas.box p := (hXHeld (.inl p)).trans (hHStored p)
  have hFixedBank (p : τ) : X.box (.inr (.inr p)) = bankAtlas.box p := (hXHeld (.inr p)).trans (hHBank p)
  have hRunNested (q : run) : (rawRun q).IsNestedIn (X.box (.inl q)) := by
    apply HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset
    · intro j
      have hWidth := (hGeom q.val.val q.val.property.1).minimum_width (movie.succAbove j)
      have hPos := (Int.natCast_pos.mpr (hMin.trans_le hMinPhysical)).trans_le hWidth
      have hNest := (realized.runFootprint q.val).geometry.contains_hole (movie.succAbove j)
      change _ ≤ (original q.val.val).lower (movie.succAbove j) ∧
        (original q.val.val).lower (movie.succAbove j) ≤ (original q.val.val).upper (movie.succAbove j) ∧ _ at hNest
      change (realized.runFootprint q.val).reserve.lower (movie.succAbove j) <
        (realized.runFootprint q.val).reserve.upper (movie.succAbove j)
      omega
    · exact X.contains (.inl q)
  exact ⟨X.box, birth, hFixedStored, hFixedBank,
    fun p q => (hFixedBank q) ▸ birth.sourceStation p (.inr (.inr q)),
    fun p q => (hFixedStored q) ▸ birth.sourceStation p (.inr (.inl q)),
    fun p q => ((birth.sourceStation p (.inl q)).symm.mono_endpoints
      (fun j => ⟨(hRunNested q j).1, (hRunNested q j).2.2⟩)).symm⟩

end ContinuousRectangleTilings.LiteralCohortTags


