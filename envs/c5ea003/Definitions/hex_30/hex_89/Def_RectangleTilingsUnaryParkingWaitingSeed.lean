-- Prove2me | Definitions.hex_30.hex_89.Def_RectangleTilingsUnaryParkingWaitingSeed
-- name    : RectangleTilingsUnaryParkingWaitingSeed
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:00:49.712482+00:00
-- url     : https://prove2.me/theorems/30890e45-d575-5d61-99f0-5826c0c9da42
-- title:
--   RectangleTilingsUnaryParkingWaitingSeed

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
import Definitions.hex_4e.hex_9d.Def_RectangleTilingsEventUnaryParkingJoin
import Definitions.hex_04.hex_52.Def_RectangleTilingsOutgoingSliceWaiting
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_fa.hex_a2.Def_RectangleTilingsUnaryParkingOrder
import Definitions.hex_10.hex_14.Def_RectangleTilingsUnaryParkingAssembly
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_65.hex_1c.Def_RectangleTilingsBoundaryRecoderBridgePads

/-! The literal last slice of a completed unary parking segment contains
exactly its parked lane catalogue.  Its checked positive stage therefore
supplies every following periodic wait without a second chart selection.
-/

set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section

namespace ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors

open ProjectedArray
open scoped Classical

variable {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish arrival : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}
  (D : UnaryParkingConnectors (P := P) R C hCount arrival minWidth)

theorem streams_lastSlice_eq_parked (hMin : 0 < minWidth) :
    let streams := (Finset.univ.biUnion fun p : ↥I => (D.X p).cells) ∪
      (Finset.univ.biUnion fun p : ↥I => (D.Y p).cells)
    projectedRegionSlice movie (finish - 1) streams =
      I.biUnion (fun p => (R.parked p).footprint.finsetCells) := by
  intro streams
  have hEnd (p : ↥I) : (D.X p).arrival + ((D.X p).arrivalWidth : ℤ) ≤ finish - 1 := by
    have ht := congrArg PeriodicMovieClip.start (D.arrivalExact p)
    have hw := congrArg PeriodicMovieClip.width (D.arrivalExact p)
    change (D.X p).arrival = (C.cell (unaryOrder I p.val)).lower at ht
    change (D.X p).arrivalWidth = D.before p at hw
    rw [ht, hw]
    have hk : unaryOrder I p.val < C.count := hCount.symm ▸ unaryOrder_lt p.property
    have hBound := (C.cell_bounds hk).2
    have hWidth := (C.cell (unaryOrder I p.val)).width_cast
    have hSum := Int.ofNat_le.mpr (D.slotWidth p)
    have hAfter : (1 : ℤ) ≤ D.after p := Int.ofNat_le.mpr (hMin.trans_le (D.widths p).2.2.1)
    push_cast at hSum
    omega
  have hBegin (p : ↥I) : (D.Y p).outgoing.start ≤ finish - 1 := by
    have ht := congrArg PeriodicMovieClip.start (D.departingExact p)
    change (D.Y p).outgoing.start = (C.cell (unaryOrder I p.val)).lower +
      ((C.cell (unaryOrder I p.val)).width : ℤ) - (D.after p : ℤ) at ht
    rw [ht]
    have hk : unaryOrder I p.val < C.count := hCount.symm ▸ unaryOrder_lt p.property
    have hBound := (C.cell_bounds hk).2
    have hWidth := (C.cell (unaryOrder I p.val)).width_cast
    have hAfter : (1 : ℤ) ≤ D.after p := Int.ofNat_le.mpr (hMin.trans_le (D.widths p).2.2.1)
    omega
  ext x
  constructor
  · intro hx
    have hx4 := (mem_projectedRegionSlice movie (finish - 1) streams x).mp hx
    rcases Finset.mem_union.mp hx4 with hx | hx
    · obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hx
      have ht := ((D.X p).mem_cells_iff_interval _).mp hp
      simp only [Fin.insertNth_apply_same] at ht
      exact (not_lt_of_ge (hEnd p) ht.2.1).elim
    · obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hx
      have ht := ((D.Y p).mem_cells_iff_interval _).mp hp
      have hm := ht.2.2
      rw [D.Yfoot p] at hm
      exact Finset.mem_biUnion.mpr ⟨p.val, p.property, by simpa only [Fin.removeNth_insertNth] using hm⟩
  · intro hx
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
    let q : ↥I := ⟨p, hp⟩
    apply (mem_projectedRegionSlice movie (finish - 1) streams x).mpr
    apply Finset.mem_union_right
    apply Finset.mem_biUnion.mpr
    refine ⟨q, Finset.mem_univ _, ((D.Y q).mem_cells_iff_interval _).mpr ?_⟩
    simp only [Fin.insertNth_apply_same, Fin.removeNth_insertNth]
    refine ⟨hBegin q, ?_, ?_⟩
    · have he := D.finalCut q
      have hn := Int.natCast_nonneg (D.Y q).arrivalWidth
      omega
    · rw [D.Yfoot q]
      exact hx

theorem reserve_lastSlice_eq_parked (hMin : 0 < minWidth) (hHeight : 0 < C.height) :
    let streams := (Finset.univ.biUnion fun p : ↥I => (D.X p).cells) ∪
      (Finset.univ.biUnion fun p : ↥I => (D.Y p).cells)
    projectedRegionSlice movie (finish - 1)
      (streams.filter fun u => start ≤ u movie ∧ u movie < finish) =
        I.biUnion (fun p => (R.parked p).footprint.finsetCells) := by
  intro streams
  have hBounds : start ≤ finish - 1 ∧ finish - 1 < finish := by
    have he := C.height_cast
    have hp := Int.natCast_pos.mpr hHeight
    omega
  have he : projectedRegionSlice movie (finish - 1)
      (streams.filter fun u => start ≤ u movie ∧ u movie < finish) =
        projectedRegionSlice movie (finish - 1) streams := by
    ext x
    simp only [mem_projectedRegionSlice, Finset.mem_filter, Fin.insertNth_apply_same]
    exact and_iff_left hBounds
  rw [he]
  exact D.streams_lastSlice_eq_parked hMin

theorem wait_after_actualParking {scale : ℕ}
    (held : ArrayBoundary P movie scale) (physical : Finset (Site 3))
    (hMin : 0 < minWidth) (hHeight : 0 < C.height)
    (hM : ∀ T ∈ P, (T movie : ℕ) ∣ (M : ℕ))
    (waitStart : ℤ) (waitHeight : ℕ) (hWait : 0 < waitHeight) (hPeriod : (M : ℕ) ∣ waitHeight) :
    let streams := (Finset.univ.biUnion fun p : ↥I => (D.X p).cells) ∪
      (Finset.univ.biUnion fun p : ↥I => (D.Y p).cells)
    let reserve := streams.filter fun u => start ≤ u movie ∧ u movie < finish
    PositiveArrayStage ambient.finsetCells held held
      (extrudedRegion movie start C.height physical ∪ reserve) start C.height →
    held.PhaseMatched M (held.periodicRepresentative M) ∧
      (held.periodicRepresentative M).carriers = held.carriers ∧
      (held.periodicRepresentative M).footprintSupport = held.footprintSupport ∧
      PositiveArrayStage ambient.finsetCells (held.periodicRepresentative M) (held.periodicRepresentative M)
        (extrudedRegion movie waitStart waitHeight
          (physical ∪ I.biUnion (fun p => (R.parked p).footprint.finsetCells))) waitStart waitHeight := by
  intro streams reserve hPark
  have hz : start ≤ finish - 1 ∧ finish - 1 < start + (C.height : ℤ) := by
    have he := C.height_cast
    have hp := Int.natCast_pos.mpr hHeight
    omega
  have hPhysical : projectedRegionSlice movie (finish - 1)
      (extrudedRegion movie start C.height physical) = physical := by
    ext x
    exact (mem_projectedRegionSlice_extrudedRegion movie start (finish - 1) C.height physical x).trans
      (and_iff_right hz)
  have hReserve : projectedRegionSlice movie (finish - 1)
      (extrudedRegion movie start C.height physical ∪ reserve) =
        physical ∪ I.biUnion (fun p => (R.parked p).footprint.finsetCells) := by
    have hSlices : projectedRegionSlice movie (finish - 1)
        (extrudedRegion movie start C.height physical ∪ reserve) =
          projectedRegionSlice movie (finish - 1) (extrudedRegion movie start C.height physical) ∪
            projectedRegionSlice movie (finish - 1) reserve := by
      ext x
      simp only [mem_projectedRegionSlice, Finset.mem_union]
    rw [hSlices, hPhysical, D.reserve_lastSlice_eq_parked hMin hHeight]
  exact hPark.wait_of_constantInventory_slice (finish - 1) hz _ hReserve M hM waitStart waitHeight hWait hPeriod

end ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors


