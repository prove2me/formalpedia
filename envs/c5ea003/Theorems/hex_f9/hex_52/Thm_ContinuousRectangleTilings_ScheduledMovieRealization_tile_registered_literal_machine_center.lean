-- Prove2me | Theorems.hex_f9.hex_52.Thm_ContinuousRectangleTilings_ScheduledMovieRealization_tile_registered_literal_machine_center
-- name    : ContinuousRectangleTilings.ScheduledMovieRealization.tile_registered_literal_machine_center
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T13:16:01.122265+00:00
-- url     : https://prove2.me/theorems/f9528e7c-8865-50cb-99b0-61ae5f5b0665
-- title:
--   The positive central slab with registered outside and machine sources
-- statement:
--   Under the stated schedule, array machine, collector catalogue and charge hypotheses, the theorem gives a finite tiling of the exact central slab after reserving the held middle-array footprints, wrapped physical cells and the two families of literal outside and machine bridges.
-- source:
--   Lean project Theorems/RectangleTilingsRegisteredLiteralMachineCenter.lean, lines 37–225. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and positive local geometry (lines 194–204).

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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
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
import Definitions.hex_fc.hex_17.Def_RectangleTilingsTerminalStreamCharge
import Definitions.hex_4b.hex_bf.Def_RectangleTilingsLiteralMovieClipReadback
import Definitions.hex_21.hex_c8.Def_RectangleTilingsExactGuardedArrayMachine
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_22.hex_d9.Def_RectangleTilingsScheduledOutsideArrayBalance
import Definitions.hex_47.hex_e8.Def_RectangleTilingsRealizedMovieRestoration
import Definitions.hex_b7.hex_ff.Def_RectangleTilingsRealizedPhysicalGeometry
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
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_c9.hex_3a.Def_RectangleTilingsStreamBridgeReadback
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_a8.hex_db.Def_RectangleTilingsBackwardUnaryParkingCharge
import Definitions.hex_93.hex_f3.Def_RectangleTilingsParkedCollectorSpatialCatalogue
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_44.hex_51.Def_RectangleTilingsMachineRecodingTiming
import Definitions.hex_8d.hex_39.Def_RectangleTilingsCollectorMachineSourceInterleave
import Definitions.hex_e3.hex_bc.Def_RectangleTilingsBilateralMachineCollectorBridges
import Definitions.hex_51.hex_74.Def_RectangleTilingsUniformParkedCollectorCenterBudget
import Definitions.hex_14.hex_46.Def_RectangleTilingsUniformMiddleCollectorNumerics
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_38.hex_f0.Def_RectangleTilingsProtectedFixedOutsideArrayMachine
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_de.hex_cd.Def_RectangleTilingsParallelArrayMovieParts
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_3b.hex_1b.Def_RectangleTilingsGroupedPhaseBudgets
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_d9.hex_3a.Def_RectangleTilingsActualContinuingLaneCatalogue
import Definitions.hex_84.hex_a1.Def_RectangleTilingsActualConstructedCollectorPhase
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Use the same actual original and parked channels in the center, the
outside stage reserves, and the final literal machine world. -/

set_option autoImplicit false
set_option maxHeartbeats 9500000
noncomputable section

section
namespace ContinuousRectangleTilings.ScheduledMovieRealization
end ContinuousRectangleTilings.ScheduledMovieRealization
open ContinuousRectangleTilings
open ContinuousRectangleTilings.ScheduledMovieRealization
open ProjectedArray StraightMovieBridge
open scoped Classical BigOperators

theorem ContinuousRectangleTilings.ScheduledMovieRealization.tile_registered_literal_machine_center
    {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top H middle gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + middle + H)
      gap countBound maxWidth expansion a K}
    (W : ScheduledMovieRealization S)
    {scale collar center : ℕ} {room : HalfOpenLatticeBox 3} {L R : ArrayBoundary P movie scale}
    (X : FixedOutsideSplitArrayMachine P M movie scale room L R S.time.lo H middle)
    (T : MachineRecodingTiming M S.time.lo H middle collar center)
    (C : LiteralMovieChronology T.left.upper T.right.lower M)
    {cutoff minimum capMinimum scale3 oldBound pad physicalBound rawBound physicalCount sourceCount : ℕ}
    {kb oldFat oldClear : Fin 3 → ℕ}
    (budget : ParkedCollectorCenterBudget P M movie cutoff minimum capMinimum scale3 oldBound pad
      physicalBound rawBound physicalCount sourceCount kb oldFat oldClear)
    (hP : TwoAxisCondition P) (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ))
    (hLen : 0 < H + middle + H)
    {g0 B0 G sourceWidth exportBound trackSpace trackCount : ℕ} {portGuard : ℤ}
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    (hMachine : GuardedExactArrayMachineData X sourceWidth exportBound trackSpace trackCount portGuard)
    (hRoom : room.IsNestedIn (projectedLatticeBox A movie))
    (hRoomWall : ∀ j,
      (projectedLatticeBox A movie).lower j + (budget.numerics.sourceGuard : ℤ) ≤ room.lower j ∧
      room.upper j + (budget.numerics.sourceGuard : ℤ) ≤ (projectedLatticeBox A movie).upper j)
    (hRoomPhysical : ∀ p ∈ S.time.active,
      room.SeparatedBy (projectedLatticeBox (B p) movie) (budget.numerics.sourceGuard : ℤ))
    (hGuardPhysical : budget.numerics.sourceGuard ≤ G)
    (hGuardTrack : budget.numerics.sourceGuard ≤ trackSpace)
    (hMinPhysical : budget.spineMinimum ≤ g0) (hMinTrack : budget.spineMinimum ≤ scale)
    (hBoundPhysical : B0 ≤ physicalBound) (hBoundTrack : scale * (M : ℕ) ≤ physicalBound)
    (hCountPhysical : S.time.active.card + trackCount ≤ physicalCount)
    {α β κ : Type}
    (J : Finset α) (XL YL : α → StraightMovieBridge M movie)
    (E : Finset β) (XR YR : β → StraightMovieBridge M movie)
    (sourceL : α → Finset (Site 4)) (sourceR : β → Finset (Site 4))
    {lw rw lb rb : ℕ}
    (Sₗ : LiteralMoviePorts M movie (S.time.lo + (H : ℤ)) lw lb true X.forward)
    (Sᵣ : LiteralMoviePorts M movie (S.time.lo + ((H + middle : ℕ) : ℤ)) rw rb false X.backward)
    (parkedL : Fin Sₗ.count → PeriodicMovieClip M movie) (parkedR : Fin Sᵣ.count → PeriodicMovieClip M movie)
    (F : MachineCollectorFace (P := P) (minWidth := minimum) Sₗ C parkedL)
    (D : MachineCollectorFace (P := P) (minWidth := minimum) Sᵣ C parkedR)
    (Q : Finset κ) (obstacle : κ → HalfOpenLatticeBox 3)
    (hOutside : CollectorSpatialCatalogue M movie (projectedLatticeBox A movie)
      (J.disjSum E) (continuingLaneClip YL YR) Q obstacle
      cutoff minimum pad rawBound oldBound budget.numerics.sourceGuard)
    (hRegistered : CollectorSpatialCatalogue M movie (projectedLatticeBox A movie)
      ((Finset.univ : Finset (Fin Sₗ.count)).disjSum (Finset.univ : Finset (Fin Sᵣ.count)))
      (Sum.elim parkedL parkedR) (Q.disjSum (J.disjSum E))
      (Sum.elim obstacle (fun p => (continuingLaneClip YL YR p).footprint))
      cutoff minimum pad rawBound oldBound budget.numerics.sourceGuard)
    (hRegPhysical : ∀ p ∈ S.time.active, ∃ q ∈ Q, (projectedLatticeBox (B p) movie).IsNestedIn (obstacle q))
    (hRegTrack : ∀ p ∈ X.parts.middleInput.carriers, ∃ q ∈ Q,
      (arrayFootprint movie (X.parts.middleInput.atom p) scale).IsNestedIn (obstacle q))
    (hAmbient : ∀ j, (budget.numerics.ambientMinimum : ℤ) ≤
      (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j)
    (hClock : ∀ k < C.count, budget.numerics.movieMinimum ≤ (C.cell k).width)
    (hCount : C.count = 3 * (M : ℕ)) (hSources : J.card + E.card + Sₗ.count + Sᵣ.count ≤ sourceCount)
    (hWidth : minimum + (M : ℕ) ≤ oldBound)
    (hLeft : ∀ p ∈ J, (YL p).cut ≤ T.left.upper ∧
      (YL p).arrival = (C.cell (actualCollectorReceive YL p)).lower ∧
      (YL p).arrivalWidth ≤ (C.cell (actualCollectorReceive YL p)).width)
    (hRight : ∀ p ∈ E, T.right.lower ≤ (YR p).arrival ∧
      (YR p).cut = (C.cell (actualCollectorEmit YR p)).upper ∧
      (YR p).outgoing.width ≤ (C.cell (actualCollectorEmit YR p)).width)
    (hLeftWidth : ∀ p ∈ J, minimum ≤ (YL p).arrivalWidth ∧ (YL p).arrivalWidth ≤ oldBound)
    (hRightWidth : ∀ p ∈ E, minimum ≤ (YR p).outgoing.width ∧ (YR p).outgoing.width ≤ oldBound)
    (hSource : (∑ p ∈ J, finiteRegionCharge P (sourceL p)) + (∑ p ∈ E, finiteRegionCharge P (sourceR p)) +
      finiteRegionCharge P (X.forward ∪ X.backward) = 0)
    (hL : ∀ p ∈ J, finiteRegionCharge P (sourceL p) + finiteRegionCharge P (YL p).incoming.movieCells = 0)
    (hR : ∀ p ∈ E, finiteRegionCharge P (sourceR p) + finiteRegionCharge P (YR p).outgoing.movieCells = 0)
    (hPrefix : ∀ p ∈ J, ∀ u ∈ (XL p).cells, u movie < T.left.upper)
    (hSuffix : ∀ p ∈ E, ∀ u ∈ (XR p).cells, T.right.lower ≤ u movie) :
    let base := (projectedLatticeBox A movie).finsetCells
    let free := base \ X.parts.middleInput.footprintSupport
    let channelL := Sum.elim (fun p => (XL p).cells ∪ (YL p).cells) (fun p => (F.original p).cells ∪ (F.bridge p).cells)
    let channelR := Sum.elim (fun p => (XR p).cells ∪ (YR p).cells) (fun p => (D.original p).cells ∪ (D.bridge p).cells)
    let streams := ((J.disjSum Finset.univ).biUnion channelL) ∪ ((E.disjSum Finset.univ).biUnion channelR)
    FiniteRegionTiling P (extrudedRegion movie T.left.upper center free \ (W.wrappedPhysical ∪ streams)) := by sorry
