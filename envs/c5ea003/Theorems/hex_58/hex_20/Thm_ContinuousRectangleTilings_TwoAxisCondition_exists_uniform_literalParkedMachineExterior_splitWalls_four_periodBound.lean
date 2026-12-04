-- Prove2me | Theorems.hex_58.hex_20.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_uniform_literalParkedMachineExterior_splitWalls_four_periodBound
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_literalParkedMachineExterior_splitWalls_four_periodBound
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T13:19:37.699011+00:00
-- url     : https://prove2.me/theorems/5820e3ed-3f3e-5e3f-a852-ee18a741dd29
-- title:
--   A positive machine exterior around the actual parked lanes
-- statement:
--   For a realized schedule with its fixed machine room and separated parked clips, the theorem gives a positive projected tiling outside the exact active physical boxes, parked lanes and machine room. Its early minimum is at most the common period, and its size and gap conditions account for the required stationary enclosure growth.
-- source:
--   Lean project Theorems/RectangleTilingsLiteralParkedMachineExterior.lean, lines 107–213. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and local geometry (lines 194–204).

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
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_93.hex_f3.Def_RectangleTilingsParkedCollectorSpatialCatalogue
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_31.hex_c8.Def_RectangleTilingsStationaryUnaryRod
import Definitions.hex_d9.hex_22.Def_RectangleTilingsSharedMovieEndpointAdditionalObstacles
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_44.hex_51.Def_RectangleTilingsMachineRecodingTiming
import Definitions.hex_fc.hex_17.Def_RectangleTilingsTerminalStreamCharge
import Definitions.hex_b4.hex_68.Def_RectangleTilingsCollectorResidualAssembly
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_38.hex_f0.Def_RectangleTilingsProtectedFixedOutsideArrayMachine
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_62.hex_22.Def_RectangleTilingsSelectedArrayUpdates
import Definitions.hex_d2.hex_9a.Def_RectangleTilingsLiteralMoviePortsUnion
import Definitions.hex_34.hex_be.Def_RectangleTilingsArrayStripTiming
import Definitions.hex_a1.hex_2d.Def_RectangleTilingsOutsideArrayEndpoints
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_9d.hex_e2.Def_RectangleTilingsSpatialArrayStages
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_86.hex_5d.Def_RectangleTilingsWallPhaseStationaryEnclosure
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_a7.hex_d2.Def_RectangleTilingsNativeRoomSelection
import Definitions.hex_df.hex_b8.Def_RectangleTilingsOrdinaryStationaryEnclosures
import Definitions.hex_f7.hex_4c.Def_RectangleTilingsCommonAtlasCuts
import Definitions.hex_3a.hex_98.Def_RectangleTilingsRetainedEnclosureAtlas
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_22.hex_d9.Def_RectangleTilingsScheduledOutsideArrayBalance
import Definitions.hex_47.hex_e8.Def_RectangleTilingsRealizedMovieRestoration
import Definitions.hex_b7.hex_ff.Def_RectangleTilingsRealizedPhysicalGeometry
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The wall-phase exterior uses the actual parked clips selected at the outside events. -/
set_option autoImplicit false
set_option maxHeartbeats 8500000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_literalParkedMachineExterior_splitWalls_four_periodBound {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧ minimum ≤ (M : ℕ) ∧ ∀ laneCount oldCount oldBound : ℕ,
    ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
    ∀ {ι κ τ : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4}
      {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie}
      {bottom top length gap countBound maxWidth expansion a K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
      (W : ScheduledMovieRealization S) (g0 Gclose : ℕ)
      (J : Finset κ) (O : κ → HalfOpenLatticeBox 3)
      (events side width depth margin outer guard : ℕ)
      (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) J O side width depth margin outer guard)
      (V : Finset τ) (parkedClip : τ → PeriodicMovieClip M movie) (parkGap parkMargin : ℕ)
      (mesh reach bound : ℕ),
    let base := projectedLatticeBox A movie
    let old := fun p => projectedLatticeBox (B p) movie
    let physical := S.time.active.biUnion (fun p => (old p).finsetCells)
    let parked := V.biUnion (fun q => (parkedClip q).footprint.finsetCells)
    let grow := max (4 * mesh) (reach + 2 * mesh)
    0 < length → I.card ≤ oldCount → V.card ≤ laneCount →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 oldBound Gclose (kind p)) →
    ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (Gclose : ℤ)) →
    finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0 →
    minimum ≤ g0 → clearance ≤ Gclose → 8 * mesh + 1 ≤ Gclose →
    max minimum (max fat clearance) ≤ mesh → (M : ℕ) ∣ mesh → bound + minimum ≤ reach → fat ≤ reach →
    2 * fat + (M : ℕ) ≤ mesh →
    (∀ j, (2 * (reach : ℤ) + 4 * (mesh : ℤ) + (fat : ℤ)) ≤ base.upper j - base.lower j) →
    (∀ j, (oldBound : ℤ) + 8 * (mesh : ℤ) < base.upper j - base.lower j) →
    (∀ j, (bound : ℤ) + 2 * (grow : ℤ) < base.upper j - base.lower j) →
    minimum ≤ width → minimum ≤ depth → 4 * mesh ≤ outer →
    ((M : ℕ) + 1) * width ≤ bound → depth ≤ bound →
    2 * grow + 1 ≤ guard → 4 * mesh + grow + 1 ≤ guard → guard ≤ parkGap →
    4 * mesh ≤ parkMargin →
    (∀ p ∈ V, G.machine.SeparatedBy (parkedClip p).footprint (parkGap : ℤ)) →
    (∀ p ∈ S.time.active, ∃ q ∈ J, O q = old p) →
    (∀ p ∈ S.time.active, ∀ q ∈ V, (old p).SeparatedBy (parkedClip q).footprint (parkGap : ℤ)) →
    ((V : Set τ).Pairwise fun p q => (parkedClip p).footprint.SeparatedBy (parkedClip q).footprint (parkGap : ℤ)) →
    (∀ p ∈ V, StationaryUnaryRod base (parkedClip p) minimum bound minimum) →
    (∀ p ∈ V, ∀ j ≠ (parkedClip p).normal, base.lower j + (parkMargin : ℤ) ≤ (parkedClip p).footprint.lower j ∧
      (parkedClip p).footprint.upper j + (parkMargin : ℤ) ≤ base.upper j) →
    (physical ∪ parked) ⊆ base.finsetCells \ G.machine.finsetCells ∧
    FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie)
      (base.finsetCells \ ((physical ∪ parked) ∪ G.machine.finsetCells)) := by sorry
