-- Prove2me | Definitions.hex_fb.hex_d0.Def_RectangleTilingsTimedNativeBackwardHandoff
-- name    : RectangleTilingsTimedNativeBackwardHandoff
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:22:30.644717+00:00
-- url     : https://prove2.me/theorems/fbd069ce-2138-53a9-b94b-c5d8a5591b57
-- title:
--   RectangleTilingsTimedNativeBackwardHandoff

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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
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
import Definitions.hex_a8.hex_db.Def_RectangleTilingsBackwardUnaryParkingCharge
import Definitions.hex_e4.hex_e1.Def_RectangleTilingsOrdinaryEventParkingChronology
import Definitions.hex_5e.hex_fa.Def_RectangleTilingsRightEdgeStageSources
import Definitions.hex_68.hex_a4.Def_RectangleTilingsInitialParkedWorld
import Definitions.hex_fa.hex_a2.Def_RectangleTilingsUnaryParkingOrder
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_10.hex_14.Def_RectangleTilingsUnaryParkingAssembly
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_bf.hex_33.Def_RectangleTilingsForwardSuffixGapReadback
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_65.hex_1c.Def_RectangleTilingsBoundaryRecoderBridgePads
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! A retimed mixed upper parking keeps its positive final seed and all
finished lanes in the actual inward world. -/

set_option autoImplicit false
set_option maxHeartbeats 10000000

namespace ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors

open ProjectedArray
open scoped Classical

variable {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
    {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}
    {F : FixedRunParking M movie ambient I source J obstacle gap margin}
    {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}
    (D : UnaryParkingConnectors (P := P) F C hCount finish minWidth)

theorem timedNativeBackward_handoff
    (Y : ↥I → StraightMovieBridge M movie)
    (hOut : ∀ p, (Y p).outgoing = (D.Y p).outgoing)
    (hOld : ((Finset.univ.biUnion fun p => (Y p).cells).filter fun u => u movie < finish) =
      ((Finset.univ.biUnion fun p => (D.Y p).cells).filter fun u => u movie < finish))
    (hSource : ∀ p ∈ I, (source p).footprint.IsNestedIn ambient)
    (hMin : 0 < minWidth) (hHeight : 0 < C.height)
    (physicalNative : Finset (Site 4)) (physicalProjected : Finset (Site 3))
    (collector : ℤ) (hArrive : ∀ p, collector ≤ (Y p).arrival)
    {scale : ℕ} (held : ArrayBoundary P movie scale) :
    let base := ambient.finsetCells
    let capWorld := Finset.univ.biUnion fun p => (D.X p).cells ∪ (Y p).cells
    let parked := I.biUnion fun p => (F.parked p).footprint.finsetCells
    let world := reflectRegion movie 0 physicalNative ∪ capWorld
    physicalNative ∩ extrudedRegion movie (-finish) C.height base =
      extrudedRegion movie (-finish) C.height physicalProjected →
    PositiveArrayStage base held held
      (extrudedRegion movie start C.height physicalProjected ∪
        D.literalBridgeCells.filter (fun u => start ≤ u movie ∧ u movie < finish)) start C.height →
    RightEdgeStageSource M base world held finish ∧
    (∀ (lo : ℤ) (height : ℕ), finish ≤ lo → lo + (height : ℤ) ≤ collector →
      maskedMovieSlice movie (lo - 1) capWorld base = parked ∧
      capWorld ∩ extrudedRegion movie lo height base = extrudedRegion movie lo height parked) := by
  intro base capWorld parked world hPhysical hPark
  have hClock : start + (C.height : ℤ) = finish := by have h := C.height_cast; omega
  have hEnd : 0 - (-finish + (C.height : ℤ)) = start := by omega
  have hStationary : (reflectRegion movie 0 physicalNative) ∩ extrudedRegion movie start C.height base =
      extrudedRegion movie start C.height physicalProjected := by
    have hInter : reflectRegion movie 0
        (physicalNative ∩ extrudedRegion movie (-finish) C.height base) =
        reflectRegion movie 0 physicalNative ∩
          reflectRegion movie 0 (extrudedRegion movie (-finish) C.height base) := by
      ext u
      simp only [mem_reflectRegion, Finset.mem_inter]
    have h := congrArg (reflectRegion movie 0) hPhysical
    rwa [hInter, reflectRegion_movie_extruded, reflectRegion_movie_extruded, hEnd] at h
  have hParkFoot (p : ↥I) : (Y p).outgoing.footprint = (F.parked p.val).footprint := by
    rw [hOut p, D.Yfoot]
  have hCapSplit : capWorld = (Finset.univ.biUnion fun p => (D.X p).cells) ∪
      (Finset.univ.biUnion fun p => (Y p).cells) := by
    ext u
    simp only [capWorld, Finset.mem_biUnion, Finset.mem_union, Finset.mem_univ, true_and]
    exact exists_or
  have hCapOld : capWorld.filter (fun u => u movie < finish) =
      D.literalBridgeCells.filter (fun u => u movie < finish) := by
    rw [hCapSplit, literalBridgeCells, Finset.filter_union, Finset.filter_union, hOld]
  have hInside (u : Site 4) (hu : u ∈ capWorld) : movie.removeNth u ∈ base := by
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hu
    rcases Finset.mem_union.mp hp with hX | hY
    · have hFoot := ((D.X p).mem_cells_iff_interval u).mp hX |>.2.2
      rw [D.Xfoot] at hFoot
      exact (hSource p.val p.property).finsetCells_subset hFoot
    · have hFoot := ((Y p).mem_cells_iff_interval u).mp hY |>.2.2
      rw [hParkFoot] at hFoot
      exact (F.nested p.val p.property).finsetCells_subset hFoot
  have hClip : capWorld ∩ extrudedRegion movie start C.height base =
      D.literalBridgeCells.filter (fun u => start ≤ u movie ∧ u movie < finish) := by
    ext u
    have hAt := Finset.ext_iff.mp hCapOld u
    simp only [Finset.mem_filter] at hAt
    simp only [Finset.mem_inter, mem_extrudedRegion, hClock, Finset.mem_filter]
    constructor
    · rintro ⟨hu, hl, hh, _⟩
      exact ⟨(hAt.mp ⟨hu, hh⟩).1, hl, hh⟩
    · rintro ⟨hu, hl, hh⟩
      have hs := (hAt.mpr ⟨hu, hh⟩).1
      exact ⟨hs, hl, hh, hInside u hs⟩
  have hStage : PositiveArrayStage base held held
      (world ∩ extrudedRegion movie start C.height base) start C.height := by
    simpa only [world, Finset.union_inter_distrib_right, hStationary, hClip] using hPark
  refine ⟨RightEdgeStageSource.constant held start C.height hHeight hClock hStage
    ⟨rfl, fun _ _ => Nat.ModEq.refl _⟩, ?_⟩
  have hDone (p : ↥I) : (D.X p).arrival + ((D.X p).arrivalWidth : ℤ) < finish := by
    have ht := congrArg PeriodicMovieClip.start (D.arrivalExact p)
    have hw := congrArg PeriodicMovieClip.width (D.arrivalExact p)
    change (D.X p).arrival = (C.cell (unaryOrder I p.val)).lower at ht
    change (D.X p).arrivalWidth = D.before p at hw
    rw [ht, hw]
    have hk : unaryOrder I p.val < C.count := hCount.symm ▸ unaryOrder_lt p.property
    have hBound := (C.cell_bounds hk).2
    have hWidth := (C.cell (unaryOrder I p.val)).width_cast
    have hSum := Int.ofNat_le.mpr (D.slotWidth p)
    have hAfter : (0 : ℤ) < D.after p := Int.natCast_pos.mpr (hMin.trans_le (D.widths p).2.2.1)
    push_cast at hSum
    omega
  have hBefore (p : ↥I) : (Y p).outgoing.start < finish := by
    rw [hOut p]
    have ht := congrArg PeriodicMovieClip.start (D.departingExact p)
    change (D.Y p).outgoing.start = (C.cell (unaryOrder I p.val)).lower +
      ((C.cell (unaryOrder I p.val)).width : ℤ) - (D.after p : ℤ) at ht
    rw [ht]
    have hk : unaryOrder I p.val < C.count := hCount.symm ▸ unaryOrder_lt p.property
    have hBound := (C.cell_bounds hk).2
    have hWidth := (C.cell (unaryOrder I p.val)).width_cast
    have hAfter : (0 : ℤ) < D.after p := Int.natCast_pos.mpr (hMin.trans_le (D.widths p).2.2.1)
    omega
  have hParked : (Finset.univ.biUnion fun p : ↥I => (Y p).outgoing.footprint.finsetCells) = parked := by
    ext u
    simp only [parked, Finset.mem_biUnion, Finset.mem_univ, true_and, hParkFoot]
    exact ⟨fun ⟨p, hu⟩ => ⟨p.val, p.property, hu⟩, fun ⟨p, hp, hu⟩ => ⟨⟨p, hp⟩, hu⟩⟩
  intro lo height hLo hHi
  have h := StraightMovieBridge.initialParkedWorld_stationary Finset.univ D.X Y finish collector base
    (fun p _ => hDone p) (fun p _ => hBefore p) (fun p _ => hArrive p)
    (fun p _ => by rw [hParkFoot]; exact (F.nested p.val p.property).finsetCells_subset)
    lo height hLo hHi
  simpa only [hParked] using h

end ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors


