-- Prove2me | solution 1 for ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput.actualAttachedStableParking
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T12:53:18.510392+00:00
-- url     : https://prove2.me/submissions/4b9812a9-4b5b-49a9-88bb-d55b182ae6f6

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
import Mathlib.Algebra.MonoidAlgebra.Lift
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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_20.hex_31.Def_RectangleTilingsUnaryParkingNestedRegistry
import Definitions.hex_f2.hex_42.Def_RectangleTilingsActualCapStartupScalars
import Definitions.hex_4f.hex_4a.Def_RectangleTilingsAttachedCapRoomReservations
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_d8.hex_ee.Def_RectangleTilingsArrayWordCatalogue
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_c9.hex_3a.Def_RectangleTilingsStreamBridgeReadback
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_4c.hex_30.Def_RectangleTilingsUpperCapWrappedRecodingInventory
import Definitions.hex_78.hex_4d.Def_RectangleTilingsActualCapCrossingGuards
import Definitions.hex_3f.hex_7f.Def_RectangleTilingsAttachedCapTimedSources
import Definitions.hex_c5.hex_a5.Def_RectangleTilingsScheduledWaitingInventory
import Definitions.hex_a9.hex_d7.Def_RectangleTilingsActualFinalOutsidePhysical
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_63.hex_a6.Def_RectangleTilingsActualAttachedStableParking
import Definitions.hex_37.hex_e7.Def_RectangleTilingsUpperCapRecodingWindow
import Definitions.hex_42.hex_26.Def_RectangleTilingsUniformRealizedUpperCap
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_31.hex_c8.Def_RectangleTilingsStationaryUnaryRod
import Definitions.hex_73.hex_e7.Def_RectangleTilingsSourceIndependentParking
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_e3.hex_23.Def_RectangleTilingsRealizedUpperCapMachine
import Definitions.hex_61.hex_5b.Def_RectangleTilingsRealizedUpperCapLookahead
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_c0.hex_6a.Def_RectangleTilingsPreselectedBatchParking
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_e4.hex_e1.Def_RectangleTilingsOrdinaryEventParkingChronology
import Definitions.hex_b7.hex_ff.Def_RectangleTilingsRealizedPhysicalGeometry
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_13.hex_cd.Def_RectangleTilingsCapEventOriginalSourceJoin
import Definitions.hex_43.hex_a3.Def_RectangleTilingsUpperCapRecodingInventory
import Definitions.hex_ab.hex_ca.Def_RectangleTilingsScheduledCapInputs
import Definitions.hex_dc.hex_5d.Def_RectangleTilingsActualEventGuardInventory
import Definitions.hex_09.hex_62.Def_RectangleTilingsActualCapStartupContracts
import Theorems.hex_5d.hex_62.Thm_ContinuousRectangleTilings_ProjectedArray_ArrayBoundary_nativeColumns_with_unchangedPhysical

/-! Realize the first parking, with either cap-only keys or a cap and its
adjacent ordinary keys, on exactly the chosen stable bank. The native
collar uses the real parked addresses and the original emission faces. -/

set_option autoImplicit false
set_option maxHeartbeats 12000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

theorem actualCapFirstParking_onStableBank
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    (E : ActualCapStartupScalars M) (G : ActualCapLateScalars M)
    (hTimed : ActualCapTimedBankCompiler P M movie E.minWidth E.slot E.transverse)
    {physicalBound nativeCount sourceCount : ℕ}
    (hPositive : ActualCapPositiveParkingCompiler P M movie E.minimumPort E.minimumPhysical E.rodMinimum
      E.rawBound E.minWidth E.phasePad E.clearance E.separation E.slotNeed physicalBound nativeCount sourceCount
      G.nativeGuard G.sourceGap G.positiveRoom)
    (hSlot : E.slotNeed ≤ E.slot) (hSlotM : (M : ℕ) ≤ E.slotNeed)
    {ν τ κ ζ : Type} [Fintype ν] {mesh : ℕ+} {phase : Site 3} {base : HalfOpenLatticeBox 3}
    {keys : Finset τ} {bankOwners : Finset κ} {bankObstacle : κ → HalfOpenLatticeBox 3}
    {side gap margin : ℕ} (L : PreselectedTransverseLanes mesh phase base keys bankOwners bankObstacle side gap margin)
    (key : ν ↪ τ) (source : ν → PeriodicMovieClip M movie) (hKey : ∀ p, key p ∈ keys)
    (window : EventInterval) (slack : ℕ) (hCountPos : 0 < Fintype.card ν)
    (hTime : Fintype.card ν * E.slot ≤ window.width) (hPeriod : (M : ℕ) ∣ window.width)
    (hSide : E.rawBound + (M : ℕ) + 2 * slack ≤ side) (hSlack : gap ≤ slack)
    (hEnds : ∀ p, (source p).start + ((source p).width : ℤ) ≤ window.lower ∧
      (source p).start + ((source p).width : ℤ) ≡ window.lower [ZMOD (M : ℤ)])
    (hRod : ∀ p, StationaryUnaryRod base (source p) E.rodMinimum E.rawBound E.clearance)
    (hSolid : ∀ p j, (source p).footprint.lower j < (source p).footprint.upper j)
    (hWidths : ∀ p j, j ≠ (source p).normal →
      ((max E.transverse E.minimumPort : ℕ) : ℤ) ≤ (source p).footprint.upper j - (source p).footprint.lower j)
    (hContact : ∀ p, let j := (source p).normal
      ((source p).footprint.lower j = base.lower j ∨ (source p).footprint.upper j = base.upper j) →
      ((E.phasePad + (M : ℕ) : ℕ) : ℤ) ≤ (source p).footprint.upper j - (source p).footprint.lower j)
    (hAvoid : ∀ p q, q ∈ keys → ∀ j, Disjoint (L.box (q, j)).finsetCells (source p).footprint.finsetCells)
    (hPair : Pairwise fun p q => (source p).footprint.SeparatedBy (source q).footprint (E.separation : ℤ))
    (hMargin : E.clearance ≤ margin) (hGap : G.sourceGap ≤ gap)
    (hSourceCount : Fintype.card ν ≤ sourceCount)
    (active : Finset ζ) (native : ζ → HalfOpenLatticeBox 3) (physical : Finset (Site 3))
    (hNativeCount : active.card ≤ nativeCount)
    (hCoverage : ∀ q ∈ active, ∃ r ∈ bankOwners, (native q).IsNestedIn (bankObstacle r))
    (hClear : ∀ p q, q ∈ active → (source p).footprint.SeparatedBy (native q) (G.sourceGap : ℤ))
    (hRoom : ∀ j, (G.positiveRoom : ℤ) ≤ base.upper j - base.lower j)
    (hNest : ∀ q ∈ active, (native q).IsNestedIn base)
    (hSize : ∀ p ∈ active, ∀ j, (E.minimumPhysical : ℤ) ≤ (native p).upper j - (native p).lower j ∧
      (native p).upper j - (native p).lower j ≤ (physicalBound : ℤ))
    (hWalls : ∀ p ∈ active, ∀ j, ((native p).lower j = base.lower j ∨ (G.nativeGuard : ℤ) ≤ (native p).lower j - base.lower j) ∧
      ((native p).upper j = base.upper j ∨ (G.nativeGuard : ℤ) ≤ base.upper j - (native p).upper j))
    (hNativePair : (active : Set ζ).Pairwise fun p q => (native p).SeparatedBy (native q) (G.nativeGuard : ℤ))
    {scale : ℕ} (held : ArrayBoundary P movie scale)
    (hHeld : ∀ p ∈ held.carriers, held.height p ≤ (M : ℕ))
    (hRead : (active.biUnion fun p => (native p).finsetCells) = physical ∪ held.footprintSupport)
    (hDis : Disjoint physical held.footprintSupport)
    (hZero : finiteRegionCharge (deleteAxisPalette P movie) (base.finsetCells \ (physical ∪ held.footprintSupport)) = 0) :
    ∃ R : FixedRunParking M movie base (Finset.univ : Finset ν) source bankOwners bankObstacle gap margin,
    ∃ C : LiteralMovieChronology window.lower window.upper M, ∃ hCount : C.count = (Finset.univ : Finset ν).card,
    ∃ D : R.UnaryParkingConnectors (P := P) C hCount window.upper E.minWidth,
      0 < C.height ∧
      (∀ p, (R.parked p).footprint.IsNestedIn (L.box (key p, (source p).normal))) ∧
      (∀ p, R.shift p = (L.pullbackKeys Finset.univ key (fun q _ => hKey q)).sourceShift slack source p) ∧
      (∀ k < C.count, E.slot ≤ (C.cell k).width) ∧
      PositiveArrayStage base.finsetCells held held
        (extrudedRegion movie window.lower C.height physical ∪
          D.literalBridgeCells.filter (fun u => window.lower ≤ u movie ∧ u movie < window.upper))
        window.lower C.height := by
  obtain ⟨R, C, hCount, ⟨D⟩, hPark, hShift, hSlots⟩ := hTimed L key source hKey window window.upper slack E.rawBound
    hCountPos hTime hPeriod le_rfl (Int.ModEq.refl _) hSide hSlack hEnds (fun p => (hRod p).nested)
    hSolid (fun p j hj => ⟨(Int.ofNat_le.mpr (le_max_left _ _)).trans (hWidths p j hj), (hRod p).maxWidth j hj⟩)
    hAvoid
  have hWidth : C.height = window.width := Int.ofNat_inj.mp (C.height_cast.trans window.width_cast.symm)
  have hHeight : (M : ℕ) ≤ C.height := by
    rw [hWidth]
    exact hSlotM.trans (hSlot.trans ((Nat.le_mul_of_pos_left _ hCountPos).trans hTime))
  let R' := R.withNestedRegistry active native hCoverage
  let D' := D.withNestedRegistry active native hCoverage
  have hKeys : (Finset.univ : Finset ν).Nonempty := by
    apply Finset.card_pos.mp
    simpa only [Finset.card_univ] using hCountPos
  have hStage := hPositive R' C hCount D' phase active physical held hMargin hGap hKeys
    (Finset.card_univ.trans_le hSourceCount) hNativeCount (fun _ h => h)
    (fun p _ => hRod p) (fun p _ => hContact p)
    (fun p _ j hj => (Int.ofNat_le.mpr (le_max_right _ _)).trans (hWidths p j hj))
    (fun _ hp _ hq h => hPair h) (fun p _ q hq => hClear p q hq)
    (fun k hk => hSlot.trans (hSlots k hk)) hHeight hHeld hRoom hNest hSize hWalls hNativePair hRead hDis hZero
  exact ⟨R, C, hCount, D, M.pos.trans_le hHeight, hPark, hShift, hSlots, hStage⟩

end ContinuousRectangleTilings

end

/-! Active non-run columns and held array columns reuse the original complete
physical-wrapper and machine-room obstacles of the parking bank. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)

theorem nativeColumns_coveredBy_bankObstacles {scale : ℕ} (held : ArrayBoundary P movie scale)
    (room : HalfOpenLatticeBox 3) (J : Finset ι) (hSubset : J ⊆ I)
    (hNonrun : ∀ p ∈ J, (kind p).isBaseRun = false)
    (hNative : ∀ p ∈ J, (projectedLatticeBox (B p) movie).IsNestedIn (projectedLatticeBox A movie))
    (hHeld : ∀ q ∈ held.carriers, (arrayFootprint movie (held.atom q) scale).IsNestedIn room) :
    let active := J.disjSum held.carriers
    let native := Sum.elim (fun p => projectedLatticeBox (B p) movie)
      (fun q => arrayFootprint movie (held.atom q) scale)
    ∀ p ∈ active, ∃ q ∈ bankObstacleKeys I, (native p).IsNestedIn (W.bankObstacle room q) := by
  intro active native p hp
  rcases p with p | p
  · have hpJ := Finset.inl_mem_disjSum.mp hp
    refine ⟨Sum.inl p, Finset.inl_mem_disjSum.mpr (hSubset hpJ), ?_⟩
    change (projectedLatticeBox (B p) movie).IsNestedIn (projectedLatticeBox (W.physicalBox p) movie)
    rw [W.physicalBox_eq_native p (hNonrun p hpJ)]
    intro j
    exact ⟨le_rfl, (hNative p hpJ j).2.1, le_rfl⟩
  · exact ⟨Sum.inr (), Finset.inr_mem_disjSum.mpr (Finset.mem_singleton_self ()),
      hHeld p (Finset.inr_mem_disjSum.mp hp)⟩

/-- The mixed upper recoding window uses the same registry as the complete
original bank, including when the first ordinary event has added arrays. -/
theorem waitingColumns_coveredBy_bankObstacles {g0 B0 G span scale : ℕ} {lo : ℤ}
    (V : ScheduledWaitingInventory P A I B movie g0 B0 G kind lo span)
    (held : ArrayBoundary P movie scale) (room : HalfOpenLatticeBox 3)
    (hHeld : ∀ q ∈ held.carriers, (arrayFootprint movie (held.atom q) scale).IsNestedIn room) :
    let active := V.active.disjSum held.carriers
    let native := Sum.elim (fun p => projectedLatticeBox (B p) movie)
      (fun q => arrayFootprint movie (held.atom q) scale)
    ∀ p ∈ active, ∃ q ∈ bankObstacleKeys I, (native p).IsNestedIn (W.bankObstacle room q) :=
  W.nativeColumns_coveredBy_bankObstacles held room V.active V.subset V.nonrun V.nested hHeld



end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! The first mixed recoding sees exactly the original active columns and
the real held array columns of the cap and its adjacent event. -/

set_option autoImplicit false
set_option maxHeartbeats 9500000

namespace ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput

open ProjectedArray
open scoped Classical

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



theorem attachedCap_nativeParkingRegistry (held : ArrayBoundary P movie scale)
    {g0 B0 G minimum bound nativeCount nativeGuard sourceGap : ℕ}
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (hHeight : 0 < S.recodingHeight) (hCap : top + 1 < g0)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p))
    (V : ScheduledWaitingInventory P A I B movie g0 B0 G kind Rcap.window.lower S.recodingHeight)
    (hMinimum : minimum ≤ min g0 scale) (hBound : max B0 (scale * (M : ℕ)) ≤ bound)
    (hCount : I.card + held.carriers.card ≤ nativeCount)
    (hNatGuard : nativeGuard ≤ G)
    (hSrcSpace : (sourceGap : ℤ) ≤ min space (lookWidth : ℤ))
    (hMachine : Z.machine.IsNestedIn (projectedLatticeBox A movie))
    (hWall : ∀ j, (projectedLatticeBox A movie).lower j + (nativeGuard : ℤ) ≤ Z.machine.lower j ∧
      Z.machine.upper j + (nativeGuard : ℤ) ≤ (projectedLatticeBox A movie).upper j)
    (hNativeRoom : ∀ p ∈ V.active, Z.machine.SeparatedBy (projectedLatticeBox (W.physicalBox p) movie) (nativeGuard : ℤ))
    (hArray : ∀ p ∈ held.carriers, (arrayFootprint movie (held.atom p) scale).IsNestedIn Z.machine)
    (hPair : (held.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (held.atom p) scale).SeparatedBy (arrayFootprint movie (held.atom q) scale) (nativeGuard : ℤ))
    (hCapArray : ∀ p : Fin Z.ports.count, ∀ q ∈ held.carriers,
      (Z.ports.footprint p).SeparatedBy (arrayFootprint movie (held.atom q) scale) (sourceGap : ℤ)) :
    let base := projectedLatticeBox A movie
    let active := V.active.disjSum held.carriers
    let box := Sum.elim (fun p => projectedLatticeBox (B p) movie) (fun q => arrayFootprint movie (held.atom q) scale)
    let physical := V.active.biUnion fun p => (projectedLatticeBox (B p) movie).finsetCells
    active.card ≤ nativeCount ∧
    (active.biUnion fun q => (box q).finsetCells) = physical ∪ held.footprintSupport ∧
    (∀ q ∈ active, (box q).IsNestedIn base) ∧
    (∀ q ∈ active, ∀ j, (minimum : ℤ) ≤ (box q).upper j - (box q).lower j ∧
      (box q).upper j - (box q).lower j ≤ (bound : ℤ)) ∧
    (∀ q ∈ active, ∀ j, ((box q).lower j = base.lower j ∨ (nativeGuard : ℤ) ≤ (box q).lower j - base.lower j) ∧
      ((box q).upper j = base.upper j ∨ (nativeGuard : ℤ) ≤ base.upper j - (box q).upper j)) ∧
    ((active : Set (ι ⊕ ArrayCarrier P)).Pairwise fun i j => (box i).SeparatedBy (box j) (nativeGuard : ℤ)) ∧
    (∀ p : Fin Z.ports.count, ∀ q ∈ active,
      (Z.ports.orientedParkingClip p).footprint.SeparatedBy (box q) (sourceGap : ℤ)) ∧
    Disjoint physical held.footprintSupport ∧
    finiteRegionCharge (deleteAxisPalette P movie) (base.finsetCells \ (physical ∪ held.footprintSupport)) = 0 ∧
    (∀ height : ℕ, Rcap.window.lower + (height : ℤ) = Rcap.window.upper →
      extrudedRegion movie Rcap.window.lower height physical =
        W.wrappedPhysical ∩ extrudedRegion movie Rcap.window.lower height base.finsetCells) := by
  intro base active box physical
  have hNative (p : ι) (hp : p ∈ V.active) :
      Z.machine.SeparatedBy (projectedLatticeBox (B p) movie) (nativeGuard : ℤ) := by
    simpa only [W.physicalBox_eq_native p (V.nonrun p hp)] using hNativeRoom p hp
  obtain ⟨hSize, hRead, hNest, hWidths, hWalls, hApart, finishCharge⟩ :=
    held.nativeColumns_with_unchangedPhysical M hM base Z.machine V.active
      (fun p => projectedLatticeBox (B p) movie) minimum bound nativeCount (nativeGuard : ℤ)
      (hMinimum.trans (min_le_right _ _)) ((le_max_right _ _).trans hBound) (Int.natCast_nonneg _)
      ((Nat.add_le_add_right V.count_le _).trans hCount) hMachine hWall hArray hPair V.nested
      (fun p hp j => ⟨(Int.ofNat_le.mpr (hMinimum.trans (min_le_left _ _))).trans (V.width p hp j).1,
        (V.width p hp j).2.trans (Int.ofNat_le.mpr ((le_max_left _ _).trans hBound))⟩)
      (fun p hp j => ⟨(V.lower p hp j).imp_right ((Int.ofNat_le.mpr hNatGuard).trans ·),
        (V.upper p hp j).imp_right ((Int.ofNat_le.mpr hNatGuard).trans ·)⟩)
      (fun _ hp _ hq hne => (V.separated hp hq hne).lower_gap (Int.ofNat_le.mpr hNatGuard)) hNative
  refine ⟨hSize, hRead, hNest, hWidths, hWalls, hApart, ?_, ?_, finishCharge V.projected_neutral,
    fun _ hTime => Rcap.stationaryInventory_wrapped_readback W hTime V⟩
  · intro p q hq
    rcases q with q | q
    · have hq' := Finset.inl_mem_disjSum.mp hq
      have hPort : (Z.ports.footprint p).SeparatedBy (projectedLatticeBox (W.physicalBox q) movie) (sourceGap : ℤ) := by
        rcases Rcap.stationary_owner_cap_or_crossing hHeight hCap hGeom V q hq' with h | h
        · exact (Z.clear_cap_physical_inventory p q h).lower_gap (hSrcSpace.trans (min_le_left _ _))
        · exact (Z.clear_crossing_physical_inventory p q h).lower_gap hSrcSpace
      simpa only [Sum.elim_inl, W.physicalBox_eq_native q (V.nonrun q hq')] using hPort
    · exact hCapArray p q (Finset.inr_mem_disjSum.mp hq)
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨q, hq, hv⟩ := Finset.mem_biUnion.mp hv
    exact Finset.disjoint_left.mp (((hNative p hp).subbox_left (hArray q hq)).disjoint_finsetCells
      (Int.natCast_nonneg _)) hv hu

end ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput

/-! Park the actual cap and adjacent backward event together with their original distinct source faces. -/

set_option autoImplicit false
set_option maxHeartbeats 9500000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical



theorem backwardCapEventSource_pairwise {M : ℕ+} {movie : Fin 4} {capFace eventFace clearance : ℤ}
    {cu cb eu eb : ℕ} {U V : Finset (Site 4)}
    (cap : LiteralMoviePorts M movie capFace cu cb false U)
    (event : LiteralMoviePorts M movie eventFace eu eb false V)
    (hCap : Pairwise fun p q => (cap.footprint p).SeparatedBy (cap.footprint q) clearance)
    (hEvent : Pairwise fun p q => (event.footprint p).SeparatedBy (event.footprint q) clearance)
    (hCross : ∀ p q, (cap.footprint p).SeparatedBy (event.footprint q) clearance) :
    ((backwardCapEventKeys cap event : Finset (Fin cap.count ⊕ Fin event.count)) :
      Set (Fin cap.count ⊕ Fin event.count)).Pairwise fun p q =>
        ((backwardCapEventSource cap event p).footprint).SeparatedBy
          (backwardCapEventSource cap event q).footprint clearance := by
  intro p _ q _ h
  rcases p with p | p <;> rcases q with q | q
  · exact hCap (fun he => h (congrArg Sum.inl he))
  · exact hCross p q
  · exact (hCross q p).symm
  · exact hEvent (fun he => h (congrArg Sum.inr he))



end ContinuousRectangleTilings

end

/-! The actual cap and first ordinary event park together at distinct,
preassigned bank addresses. Both native source times stay literal. -/

set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical



namespace ScheduledMovieRealization.UpperCapMachineOutput

variable {ι κ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  {W : ScheduledMovieRealization S}



theorem actualAttachedStableParking_p2mProof_a4569cad8fac (E : ActualCapStartupScalars M) (U : ActualCapLateScalars M)
    {coarse capWidth : ℕ}
    {X : UpperCapCollars W E.capPad coarse capWidth E.radius (U.space : ℤ)} {T : UpperCapRecodingWindow S}
    {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
    {Y : UpperCapLookahead X T regularGuard lookWidth lookReach}
    {scale arrayBound portBound rows cols width depth side margin reserveGap n : ℕ}
    {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
    {row : Fin n → Fin rows} {col : Fin n → Fin cols}
    (Z : UpperCapMachineOutput Y scale E.aperture arrayBound portBound (E.capGuard : ℤ) obstacle J
      rows cols width depth side margin U.arrayGap reserveGap n row col)
    (hTimed : ActualCapTimedBankCompiler P M movie E.minWidth E.slot E.transverse)
    {physicalBound nativeCount sourceCount : ℕ}
    (hPositive : ActualCapPositiveParkingCompiler P M movie E.minimumPort E.minimumPhysical E.rodMinimum
      E.rawBound E.minWidth E.phasePad E.clearance E.separation E.slotNeed physicalBound nativeCount sourceCount
      U.nativeGuard U.sourceGap U.positiveRoom)
    (g0 B0 G : ℕ) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (hHeight : 0 < S.recodingHeight) (hTop : top + 1 < g0)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p))
    (V : ScheduledWaitingInventory P A I B movie g0 B0 G kind T.window.lower S.recodingHeight)
    {eventWidth eventBound : ℕ} {ports : Finset (Site 4)}
    (event : LiteralMoviePorts M movie T.window.upper eventWidth eventBound false ports)
    (hCapGeo : ActualStartupPortGeometry E (projectedLatticeBox A movie) Z.ports.orientedParkingClip)
    (hEventGeo : ActualStartupPortGeometry E (projectedLatticeBox A movie) event.orientedParkingClip)
    (hCapPair : E.separation ≤ E.capGuard)
    (hEventPair : Pairwise fun p q => (event.footprint p).SeparatedBy (event.footprint q) (E.separation : ℤ))
    (hCross : ∀ p q, (Z.ports.footprint p).SeparatedBy (event.footprint q) (E.separation : ℤ))
    {τ : Type} {mesh : ℕ+} {phase : Site 3} {keys : Finset τ} {bankSide bankGap bankMargin : ℕ}
    {registryMachine : HalfOpenLatticeBox 3}
    (L : PreselectedTransverseLanes mesh phase (projectedLatticeBox A movie) keys
      (bankObstacleKeys I) (W.bankObstacle registryMachine) bankSide bankGap bankMargin)
    (key : (Fin Z.ports.count ⊕ Fin event.count) ↪ τ) (hKey : ∀ p, key p ∈ keys) (slack : ℕ)
    (hAvoid : ∀ p q, q ∈ keys → ∀ j,
      Disjoint (L.box (q, j)).finsetCells (backwardCapEventSource Z.ports event p).footprint.finsetCells)
    (hPortCount : 0 < Z.ports.count) (hBoundCount : portBound + eventBound ≤ sourceCount)
    (hRodPos : 0 < E.rodMinimum) (hSlot : E.slotNeed ≤ E.slot) (hSlotM : (M : ℕ) ≤ E.slotNeed)
    (hTime : (Z.ports.count + event.count) * E.slot ≤ T.window.width) (hPeriod : (M : ℕ) ∣ T.window.width)
    (hSide : E.rawBound + (M : ℕ) + 2 * slack ≤ bankSide) (hSlack : bankGap ≤ slack)
    (hMargin : E.clearance ≤ bankMargin) (hBankGap : U.sourceGap ≤ bankGap)
    (held : ArrayBoundary P movie scale) (hHeld : ∀ p ∈ held.carriers, held.height p ≤ (M : ℕ))
    (hMinimum : E.minimumPhysical ≤ min g0 scale) (hBound : max B0 (scale * (M : ℕ)) ≤ physicalBound)
    (hCount : I.card + held.carriers.card ≤ nativeCount)
    (hNatGuard : U.nativeGuard ≤ G) (hSrcSpace : (U.sourceGap : ℤ) ≤ min (U.space : ℤ) (lookWidth : ℤ))
    (hMachine : Z.machine.IsNestedIn (projectedLatticeBox A movie))
    (hWall : ∀ j, (projectedLatticeBox A movie).lower j + (U.nativeGuard : ℤ) ≤ Z.machine.lower j ∧
      Z.machine.upper j + (U.nativeGuard : ℤ) ≤ (projectedLatticeBox A movie).upper j)
    (hNativeRoom : ∀ p ∈ V.active, Z.machine.SeparatedBy (projectedLatticeBox (W.physicalBox p) movie) (U.nativeGuard : ℤ))
    (hArray : ∀ p ∈ held.carriers, (arrayFootprint movie (held.atom p) scale).IsNestedIn Z.machine)
    (hPair : (held.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (held.atom p) scale).SeparatedBy (arrayFootprint movie (held.atom q) scale) (U.nativeGuard : ℤ))
    (hCapArray : ∀ p : Fin Z.ports.count, ∀ q ∈ held.carriers,
      (Z.ports.footprint p).SeparatedBy (arrayFootprint movie (held.atom q) scale) (U.sourceGap : ℤ))
    (hEventArray : ∀ p : Fin event.count, ∀ q ∈ held.carriers,
      (event.footprint p).SeparatedBy (arrayFootprint movie (held.atom q) scale) (U.sourceGap : ℤ))
    (hEventNative : ∀ p : Fin event.count, ∀ q ∈ V.active,
      (event.footprint p).SeparatedBy (projectedLatticeBox (B q) movie) (U.sourceGap : ℤ))
    (hRoom : ∀ j, (U.positiveRoom : ℤ) ≤ (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j)
    (hRegistryMachine : Z.machine = registryMachine := by rfl) :
    let base := projectedLatticeBox A movie
    let source := backwardCapEventSource Z.ports event
    let srcs := backwardCapEventKeys Z.ports event
    let physical := V.active.biUnion fun p => (projectedLatticeBox (B p) movie).finsetCells
    ∃ R : FixedRunParking M movie base srcs source (bankObstacleKeys I) (W.bankObstacle registryMachine) bankGap bankMargin,
    ∃ C : LiteralMovieChronology (-T.window.upper) (-T.window.lower) M, ∃ hCount : C.count = srcs.card,
    ∃ D : R.UnaryParkingConnectors (P := P) C hCount (-T.window.lower) E.minWidth,
      0 < C.height ∧
      (∀ p, (R.parked p).footprint.IsNestedIn (L.box (key p, (source p).normal))) ∧
      (∀ p, R.shift p = (L.pullbackKeys Finset.univ key (fun q _ => hKey q)).sourceShift slack source p) ∧
      (∀ k < C.count, E.slot ≤ (C.cell k).width) ∧
      extrudedRegion movie T.window.lower C.height physical =
        W.wrappedPhysical ∩ extrudedRegion movie T.window.lower C.height base.finsetCells ∧
      PositiveArrayStage base.finsetCells held held
        (extrudedRegion movie (-T.window.upper) C.height physical ∪
          D.literalBridgeCells.filter (fun u => -T.window.upper ≤ u movie ∧ u movie < -T.window.lower))
        (-T.window.upper) C.height := by
  subst registryMachine
  intro base source srcs physical
  let window := T.window.movieOriented false
  let active := V.active.disjSum held.carriers
  let box := Sum.elim (fun q => projectedLatticeBox (B q) movie) (fun q => arrayFootprint movie (held.atom q) scale)
  have hAll : srcs = Finset.univ := backwardCapEventKeys_eq_univ Z.ports event
  have hEnd (p : Fin Z.ports.count ⊕ Fin event.count) :
      (source p).start + ((source p).width : ℤ) ≤ window.lower ∧
      (source p).start + ((source p).width : ℤ) ≡ window.lower [ZMOD (M : ℤ)] := by
    rcases p with p | p
    · change (Z.ports.orientedParkingClip p).start + ((Z.ports.orientedParkingClip p).width : ℤ) ≤ -T.window.upper ∧
        (Z.ports.orientedParkingClip p).start + ((Z.ports.orientedParkingClip p).width : ℤ) ≡ -T.window.upper [ZMOD (M : ℤ)]
      rw [Z.ports.orientedParkingClip_end p]
      exact ⟨neg_le_neg T.inside.2, T.phase.symm.neg⟩
    · change (event.orientedParkingClip p).start + ((event.orientedParkingClip p).width : ℤ) ≤ -T.window.upper ∧
        (event.orientedParkingClip p).start + ((event.orientedParkingClip p).width : ℤ) ≡ -T.window.upper [ZMOD (M : ℤ)]
      rw [event.orientedParkingClip_end p]
      exact ⟨le_rfl, Int.ModEq.refl _⟩
  have hRod (p : Fin Z.ports.count ⊕ Fin event.count) : StationaryUnaryRod base (source p) E.rodMinimum E.rawBound E.clearance :=
    Sum.rec hCapGeo.rod hEventGeo.rod p
  have hWidths (p : Fin Z.ports.count ⊕ Fin event.count) (j : Fin 3) :
      j ≠ (source p).normal → ((max E.transverse E.minimumPort : ℕ) : ℤ) ≤
        (source p).footprint.upper j - (source p).footprint.lower j := by
    rcases p with p | p
    · exact hCapGeo.width p j
    · exact hEventGeo.width p j
  have hContact (p : Fin Z.ports.count ⊕ Fin event.count) : let j := (source p).normal
      ((source p).footprint.lower j = base.lower j ∨ (source p).footprint.upper j = base.upper j) →
      ((E.phasePad + (M : ℕ) : ℕ) : ℤ) ≤ (source p).footprint.upper j - (source p).footprint.lower j :=
    Sum.rec hCapGeo.contact hEventGeo.contact p
  have hSources := backwardCapEventSource_pairwise Z.ports event
    (fun _ _ hn => (Z.port_pair hn).lower_gap (Int.ofNat_le.mpr hCapPair)) hEventPair hCross
  rw [← show srcs = backwardCapEventKeys Z.ports event from rfl, hAll, Finset.coe_univ] at hSources
  obtain ⟨hN, hRead, hNest, hSize, hWalls, hNativePair, hCapClear, hDis, hZero, hPhysical⟩ :=
    Z.attachedCap_nativeParkingRegistry held hM hHeight hTop hGeom V hMinimum hBound hCount hNatGuard hSrcSpace
      hMachine hWall hNativeRoom hArray hPair hCapArray
  have hCoverage := W.waitingColumns_coveredBy_bankObstacles V held Z.machine hArray
  have hClear (p : Fin Z.ports.count ⊕ Fin event.count) (q) (hq : q ∈ active) :
      (source p).footprint.SeparatedBy (box q) (U.sourceGap : ℤ) := by
    rcases p with p | p
    · exact hCapClear p q hq
    · rcases q with q | q
      · exact hEventNative p q (Finset.inl_mem_disjSum.mp hq)
      · exact hEventArray p q (Finset.inr_mem_disjSum.mp hq)
  have hCard : Fintype.card (Fin Z.ports.count ⊕ Fin event.count) = Z.ports.count + event.count := by simp
  have hSrcCount : Fintype.card (Fin Z.ports.count ⊕ Fin event.count) ≤ sourceCount := by
    rw [hCard]
    exact (Nat.add_le_add Z.ports.count_le event.count_le).trans hBoundCount
  rw [hAll]
  obtain ⟨R, C, hCount, D, hC, hPark, hShift, hSlots, hStage⟩ := actualCapFirstParking_onStableBank E U hTimed hPositive
    hSlot hSlotM L key source hKey window slack (by rw [hCard]; omega)
    (by simpa only [hCard, window, EventInterval.movieOriented_width] using hTime)
    (by simpa only [window, EventInterval.movieOriented_width] using hPeriod) hSide hSlack hEnd hRod
    (fun p j => lt_of_sub_pos ((Int.ofNat_lt.mpr hRodPos).trans_le ((hRod p).minWidth j)))
    hWidths hContact hAvoid (fun p q hn => hSources (Set.mem_univ p) (Set.mem_univ q) hn)
    hMargin hBankGap hSrcCount active box physical hN hCoverage hClear hRoom
    hNest hSize hWalls hNativePair held hHeld hRead hDis hZero
  have hTime' : T.window.lower + (C.height : ℤ) = T.window.upper := by
    have hc := C.height_cast
    change (C.height : ℤ) = -T.window.lower - -T.window.upper at hc
    omega
  exact ⟨R, C, hCount, D, hC, hPark, hShift, hSlots, hPhysical _ hTime', hStage⟩

end ScheduledMovieRealization.UpperCapMachineOutput
end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput.actualAttachedStableParking_p2mProof_a4569cad8fac := @ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput.actualAttachedStableParking_p2mProof_a4569cad8fac
