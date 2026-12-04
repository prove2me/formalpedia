-- Prove2me | Definitions.hex_d8.hex_f8.Def_RectangleTilingsUnaryParkingExactBoundaries
-- name    : RectangleTilingsUnaryParkingExactBoundaries
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:56:49.876814+00:00
-- url     : https://prove2.me/theorems/d8f8c82c-712c-5717-8543-6743ef5c264f
-- title:
--   RectangleTilingsUnaryParkingExactBoundaries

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
import Definitions.hex_65.hex_1c.Def_RectangleTilingsBoundaryRecoderBridgePads
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_10.hex_14.Def_RectangleTilingsUnaryParkingAssembly
import Definitions.hex_fa.hex_a2.Def_RectangleTilingsUnaryParkingOrder
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! When the parking segment is bracketed by the emission and parked
arrival cuts, its positive bridges use exactly the original emitted
ends, the reserved interior, and the literal parked ends. -/

set_option autoImplicit false
set_option maxHeartbeats 6200000
noncomputable section

namespace ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors

open StraightMovieBridge
open scoped Classical

variable {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}
  (D : UnaryParkingConnectors (P := P) R C hCount finish minWidth)

theorem exact_boundary_connectors (hSourceFace : ∀ p ∈ I, (source p).start + ((source p).width : ℤ) = start) :
    let streams := (Finset.univ.biUnion fun p : ↥I => (D.X p).cells) ∪ (Finset.univ.biUnion fun p => (D.Y p).cells)
    let reserve := streams.filter fun u => start ≤ u movie ∧ u movie < finish
    streams = ((I.biUnion fun p => (source p).movieCells) ∪ reserve) ∪
      (Finset.univ.biUnion fun p : ↥I => ((R.parked p.val).atFace finish (D.finalWidth p)).movieCells) := by
  intro streams reserve
  have hArrival (p : ↥I) : (D.Y p).arrival = finish :=
    congrArg PeriodicMovieClip.start (D.parkedExact p)
  have hBegin (p : ↥I) : start ≤ (D.Y p).outgoing.start := by
    rw [D.departingExact p]
    have hp := (C.cell_bounds (index (C := C) (hCount := hCount) p).isLt).1
    have hw : (D.after p : ℤ) ≤ ((C.cell (unaryOrder I p.val)).width : ℤ) :=
      Int.ofNat_le.mpr ((Nat.le_add_left _ _).trans (D.slotWidth p))
    change start ≤ (C.cell (unaryOrder I p.val)).lower + ((C.cell (unaryOrder I p.val)).width : ℤ) - (D.after p : ℤ)
    change start ≤ (C.cell (unaryOrder I p.val)).lower at hp
    omega
  have hEnd (p : ↥I) : (D.X p).arrival + ((D.X p).arrivalWidth : ℤ) ≤ finish := by
    have he := congrArg PeriodicMovieClip.start (D.arrivalExact p)
    change (D.X p).arrival = (C.cell (unaryOrder I p.val)).lower at he
    have hw := congrArg PeriodicMovieClip.width (D.arrivalExact p)
    change (D.X p).arrivalWidth = D.before p at hw
    rw [he, hw]
    have hBefore : (D.before p : ℤ) ≤ ((C.cell (unaryOrder I p.val)).width : ℤ) :=
      Int.ofNat_le.mpr ((Nat.le_add_right _ _).trans (D.slotWidth p))
    have hp := (C.cell_bounds (index (C := C) (hCount := hCount) p).isLt).2
    change (C.cell (unaryOrder I p.val)).upper ≤ finish at hp
    have hC := (C.cell (unaryOrder I p.val)).width_cast
    omega
  ext u
  constructor
  · intro hu
    by_cases hLo : u movie < start
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      rcases Finset.mem_union.mp hu with hx | hy
      · obtain ⟨p, _, hx⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨hx, _, hmem⟩ := (D.X p).mem_cells_iff_interval u |>.mp hx
        rw [D.sourceExact p] at hx hmem
        exact Finset.mem_biUnion.mpr ⟨p.val, p.property,
          (mem_extrudedRegion _ _ _ _ _).mpr ⟨hx, (hSourceFace p.val p.property).symm ▸ hLo, hmem⟩⟩
      · obtain ⟨p, _, hy⟩ := Finset.mem_biUnion.mp hy
        have hh := ((D.Y p).mem_cells_iff_interval u |>.mp hy).1
        exact (not_lt_of_ge ((hBegin p).trans hh) hLo).elim
    · by_cases hHi : u movie < finish
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hu, le_of_not_gt hLo, hHi⟩))
      · refine Finset.mem_union_right _ ?_
        rcases Finset.mem_union.mp hu with hx | hy
        · obtain ⟨p, _, hx⟩ := Finset.mem_biUnion.mp hx
          exact (hHi (((D.X p).mem_cells_iff_interval u |>.mp hx).2.1.trans_le (hEnd p))).elim
        · obtain ⟨p, _, hy⟩ := Finset.mem_biUnion.mp hy
          obtain ⟨_, hh, hp⟩ := (D.Y p).mem_cells_iff_interval u |>.mp hy
          rw [hArrival p] at hh
          refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, ?_⟩
          rw [← D.parkedExact p]
          change u ∈ extrudedRegion movie (D.Y p).arrival (D.Y p).arrivalWidth (D.Y p).outgoing.footprint.finsetCells
          rw [hArrival p]
          exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨le_of_not_gt hHi, hh, hp⟩
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨p, hp, hmem⟩ := Finset.mem_biUnion.mp h
        let q : ↥I := ⟨p, hp⟩
        have he := D.sourceExact q
        change (D.X q).outgoing = source p at he
        rw [← he] at hmem
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _,
          Finset.mem_union_left _ (Finset.mem_union_left _ hmem)⟩)
      · exact (Finset.mem_filter.mp h).1
    · obtain ⟨p, _, h⟩ := Finset.mem_biUnion.mp h
      rw [← D.parkedExact p] at h
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, Finset.mem_union_right _ h⟩)

end ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors


