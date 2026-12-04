-- Prove2me | Theorems.hex_4f.hex_3a.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_uniformReservedUnaryParkingSlot_withStationary_four
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_uniformReservedUnaryParkingSlot_withStationary_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T13:23:55.308198+00:00
-- url     : https://prove2.me/theorems/4f3a9dbf-36bd-54ff-844a-ed541544bf1a
-- title:
--   One positive parking slot among registered stationary rods
-- statement:
--   For a valid fixed parking arrangement in a four-dimensional palette, the theorem chooses a phase window and rounded envelopes for all other live rods, including registered fixed clips. Its conclusion gives a positive tiling of the exact parking slot once the specified local projected filling is supplied. The enclosing boxes retain the required width, wall and disjointness bounds.
-- source:
--   Lean project Theorems/RectangleTilingsReservedUnaryStationarySlot.lean, lines 16–331. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and contact geometry (lines 194–204).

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
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_ad.hex_2d.Def_RectangleTilingsLiteralGroupedPhaseSolver
import Definitions.hex_b6.hex_cd.Def_RectangleTilingsPhaseMovieFirstProjection
import Definitions.hex_18.hex_5b.Def_RectangleTilingsUniformSingleMovePhase
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_1a.hex_bd.Def_RectangleTilingsProjectedGroupedSourceGuards
import Definitions.hex_8f.hex_f5.Def_RectangleTilingsActualGroupedBlockData
import Definitions.hex_16.hex_06.Def_RectangleTilingsSingleMovePhase
import Definitions.hex_05.hex_40.Def_RectangleTilingsPrivateWrapperForeignExterior
import Definitions.hex_2b.hex_19.Def_RectangleTilingsSelectedLiteralPhaseWindow
import Definitions.hex_fa.hex_a2.Def_RectangleTilingsUnaryParkingOrder
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_c7.hex_3c.Def_RectangleTilingsPhaseCapWrapperCharge
import Definitions.hex_d5.hex_90.Def_RectangleTilingsPhaseAxisRotation
import Definitions.hex_31.hex_c8.Def_RectangleTilingsStationaryUnaryRod
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_94.hex_d1.Def_RectangleTilingsTwoWindowGridPhase
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_22.hex_91.Def_RectangleTilingsConstructedUnaryParkingSlot
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Select the continuing rods before building the native wrapper. -/

set_option autoImplicit false
set_option maxHeartbeats 7400000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open scoped Classical

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_uniformReservedUnaryParkingSlot_withStationary_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), threshold ≤ (M : ℕ) →
    ∃ minimum C : ℕ, 0 < minimum ∧ 0 < C ∧ C ≤ (M : ℕ) ∧
    ∀ bound rawBound minWidth pad : ℕ, minimum ≤ minWidth → minWidth + (M : ℕ) ≤ bound →
    ∃ moveGap depth mesh : Fin 3 → ℕ, ∃ gridMesh : ℕ,
    (∀ axis, 0 < mesh axis) ∧ 0 < gridMesh ∧ (M : ℕ) ∣ gridMesh ∧
    (∀ axis, mesh axis ≤ gridMesh ∧ twoWindowGridPhaseWidth M bound (depth axis) ≤ gridMesh) ∧
    let growth := C + 2 * gridMesh
    let rim := 3 * gridMesh + (1 + growth)
    let clearance := max (unarySlotSourceClearance M C gridMesh pad depth) (rim + growth)
    let separation := 1 + growth + growth
    ∀ {ι κ σ : Type} {ambient : HalfOpenLatticeBox 3} {I : Finset ι}
      {source : ι → PeriodicMovieClip M movie} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
      {gap margin : ℕ} {start finish arrival : ℤ}
      (R : FixedRunParking M movie ambient I source J obstacle gap margin)
      (chronology : LiteralMovieChronology start finish M) (hCount : chronology.count = I.card)
      (D : FixedRunParking.UnaryParkingConnectors (P := P) R chronology hCount arrival minWidth)
      (p : ↥I) (residue : Site 3)
      (active : Finset κ) (physical : Finset (Site 3))
      (fixed : Finset σ) (fixedClip : σ → PeriodicMovieClip M movie) (registered : σ → κ),
    let slot := chronology.cell (FixedRunParking.unaryOrder I p.val)
    let axis := (source p.val).normal
    let moving := I.erase p.val
    let live := moving.disjSum fixed
    let clip := Sum.elim (R.state (FixedRunParking.unaryOrder I) (FixedRunParking.unaryOrder I p.val)) fixedClip
    let own := fun q => (clip q).normal
    let rawRod := fun q => (clip q).footprint
    let raw := live.biUnion (fun q => (rawRod q).finsetCells)
    clearance ≤ margin → separation ≤ gap →
    (∀ j, ambient.lower j ≤ ambient.upper j) →
    (∀ q ∈ I, (source q).footprint.IsNestedIn ambient) →
    (∀ q ∈ I, ∀ j, (C : ℤ) ≤ (source q).footprint.upper j - (source q).footprint.lower j) →
    (∀ q ∈ I, let n := (source q).normal
      ((source q).footprint.lower n = ambient.lower n ∨ (source q).footprint.upper n = ambient.upper n) →
      ((pad + (M : ℕ) : ℕ) : ℤ) ≤ (source q).footprint.upper n - (source q).footprint.lower n) →
    (∀ q ∈ I, ∀ j ≠ (source q).normal,
      (minimum : ℤ) ≤ (source q).footprint.upper j - (source q).footprint.lower j ∧
      (source q).footprint.upper j - (source q).footprint.lower j ≤ (bound : ℤ)) →
    (∀ q ∈ I, ∀ j ≠ (source q).normal,
      (source q).footprint.upper j - (source q).footprint.lower j ≤ (rawBound : ℤ)) →
    (∀ q ∈ I, ∀ j ≠ (source q).normal,
      ambient.lower j + (clearance : ℤ) ≤ (source q).footprint.lower j ∧
      (source q).footprint.upper j + (clearance : ℤ) ≤ ambient.upper j) →
    (∀ q ∈ I, let n := (source q).normal
      ((source q).footprint.lower n = ambient.lower n ∨ (clearance : ℤ) ≤ (source q).footprint.lower n - ambient.lower n) ∧
      ((source q).footprint.upper n = ambient.upper n ∨ (clearance : ℤ) ≤ ambient.upper n - (source q).footprint.upper n)) →
    (∀ q ∈ I, let n := (source q).normal
      ambient.lower n < (source q).footprint.lower n ∨ (source q).footprint.upper n < ambient.upper n) →
    (I : Set ι).Pairwise (fun q u => (source q).footprint.SeparatedBy (source u).footprint (separation : ℤ)) →
    max C (max (mesh axis) (2 * (minWidth + (M : ℕ)) + moveGap axis)) ≤ slot.width →
    2 * ((pad : ℤ) + (M : ℤ)) < ambient.upper axis - ambient.lower axis →
    (∀ j ≠ axis, (gridMesh : ℤ) ≤ ambient.upper j - ambient.lower j) →
    active ⊆ J →
    (∀ q ∈ I, ∀ j ∈ J, (source q).footprint.SeparatedBy (obstacle j) (separation : ℤ)) →
    physical ⊆ active.biUnion (fun j => (obstacle j).finsetCells) →
    (∀ u ∈ fixed, StationaryUnaryRod ambient (fixedClip u) C rawBound clearance) →
    (∀ u ∈ fixed, let n := (fixedClip u).normal
      ((fixedClip u).footprint.lower n = ambient.lower n ∨ (fixedClip u).footprint.upper n = ambient.upper n) →
      ((pad + (M : ℕ) : ℕ) : ℤ) ≤ (fixedClip u).footprint.upper n - (fixedClip u).footprint.lower n) →
    (∀ u ∈ fixed, registered u ∈ J ∧ obstacle (registered u) = (fixedClip u).footprint) →
    ((fixed : Set σ).Pairwise fun u v => (fixedClip u).footprint.SeparatedBy (fixedClip v).footprint (separation : ℤ)) →
    (∀ u ∈ fixed, ∀ j ∈ active, (fixedClip u).footprint.SeparatedBy (obstacle j) (separation : ℤ)) →
    ∃ window : SelectedLiteralPhaseWindow ambient (source p.val).phaseGroup pad,
    ∃ planePhase : Site 2, ∃ basePhase : Site 3,
    (∀ j : Fin 2, basePhase (axis.succAbove (phaseLateralEquiv movie axis (phaseMovieFirstEquiv movie axis)
      (phaseMovieFirstEquiv_spec movie axis) j)) = planePhase j) ∧
    (∀ j ≠ axis, 0 ≤ basePhase j ∧ basePhase j < (gridMesh : ℤ) ∧ basePhase j ≡ residue j [ZMOD (M : ℤ)]) ∧
    (∀ b : Bool, ∀ j ≠ axis, ∀ cut,
      cut ∈ wallTrimmedGridCuts (ambient.lower j) (ambient.upper j) (basePhase j) gridMesh →
      cut ≤ (if b then (R.parked p.val).footprint else (source p.val).footprint).lower j - (depth axis : ℤ) ∨
      (if b then (R.parked p.val).footprint else (source p.val).footprint).upper j + (depth axis : ℤ) ≤ cut) ∧
    ∃ E : ι ⊕ σ → HalfOpenLatticeBox 3,
      (∀ q ∈ live, (rawRod q).IsNestedIn (E q) ∧ (E q).IsNestedIn ambient) ∧
      (∀ q ∈ live, ∀ j, (rawRod q).lower j - (E q).lower j < (growth : ℤ) ∧
        (E q).upper j - (rawRod q).upper j < (growth : ℤ)) ∧
      (∀ q ∈ live, ∀ j ≠ axis,
        (E q).lower j ∈ wallTrimmedGridCuts (ambient.lower j) (ambient.upper j) (basePhase j) gridMesh ∧
        (E q).upper j ∈ wallTrimmedGridCuts (ambient.lower j) (ambient.upper j) (basePhase j) gridMesh) ∧
      (∀ q ∈ live, ∀ j, ((E q).lower j = ambient.lower j ∨ (rim : ℤ) ≤ (E q).lower j - ambient.lower j) ∧
        ((E q).upper j = ambient.upper j ∨ (rim : ℤ) ≤ ambient.upper j - (E q).upper j)) ∧
      (∀ q ∈ live, ∀ j ≠ own q,
        (E q).upper j - (E q).lower j ≤ ((rawBound + growth + growth : ℕ) : ℤ) ∧
        ambient.lower j + (rim : ℤ) ≤ (E q).lower j ∧ (E q).upper j + (rim : ℤ) ≤ ambient.upper j) ∧
      (∀ q ∈ live,
        (((E q).upper axis ≤ ambient.lower axis ∨ window.start ≤ (E q).lower axis) ∨
          (E q).lower axis ≤ ambient.lower axis ∧ window.start ≤ (E q).upper axis) ∧
        (((E q).upper axis ≤ window.finish ∨ ambient.upper axis ≤ (E q).lower axis) ∨
          (E q).lower axis ≤ window.finish ∧ ambient.upper axis ≤ (E q).upper axis)) ∧
      (∀ q ∈ live, ∃ j ≠ axis, (M : ℤ) ∣ (E q).upper j - (E q).lower j) ∧
      ((live : Set (ι ⊕ σ)).Pairwise fun q u => (E q).SeparatedBy (E u) 1) ∧
      (∀ q ∈ live, (E q).SeparatedBy (source p.val).footprint 1 ∧ (E q).SeparatedBy (R.parked p.val).footprint 1) ∧
      Disjoint physical (live.biUnion fun q => (E q).finsetCells) ∧
      (∀ {ν : Type} (N : Finset ν) (W : ν → HalfOpenLatticeBox 3),
        FixedRunParking.UnaryParkingConnectors.NativeSlotGeometry D p window gridMesh growth basePhase physical N W →
        (∀ q ∈ fixed, ∀ v ∈ N, (fixedClip q).footprint.SeparatedBy (W v) ((1 + growth : ℕ) : ℤ)) →
        FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie)
          (((phaseCapCells ambient axis window.start window.finish ∪ N.biUnion (fun q => (W q).finsetCells)) \ physical) \
            live.biUnion (fun q => (E q).finsetCells)) →
        FiniteRegionTiling P (extrudedRegion movie slot.lower slot.width (ambient.finsetCells \ (physical ∪ raw)) \
          ((D.X p).incoming.movieCells ∪ (D.Y p).outgoing.movieCells))) := by sorry
