-- Prove2me | Definitions.hex_f9.hex_25.Def_RectangleTilingsCrossingUnaryParkingJoin
-- name    : RectangleTilingsCrossingUnaryParkingJoin
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:09:05.694047+00:00
-- url     : https://prove2.me/theorems/f925f2cb-dab3-50bc-89de-bcccdfba25c6
-- title:
--   RectangleTilingsCrossingUnaryParkingJoin

import Mathlib.Logic.Equiv.Fin.Basic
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
import Definitions.hex_b4.hex_2d.Def_RectangleTilingsUnaryParkingTemporalBounds
import Definitions.hex_fa.hex_a2.Def_RectangleTilingsUnaryParkingOrder
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_10.hex_14.Def_RectangleTilingsUnaryParkingAssembly
import Definitions.hex_c9.hex_3a.Def_RectangleTilingsStreamBridgeReadback
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift

/-! Ports emitted at different literal faces share one parking collar.
Before the collar each retains its original cells and the complete
straight lane from its own emission face to the collar entrance. -/

set_option autoImplicit false
set_option maxHeartbeats 4100000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

namespace StraightMovieBridge

theorem prefix_to_cut_readback {M : ℕ+} {movie : Fin 4} (X : StraightMovieBridge M movie)
    (cutoff : ℤ) (hLo : X.cut ≤ cutoff) (hHi : cutoff ≤ X.arrival) :
    X.cells.filter (fun u => u movie < cutoff) =
      X.outgoing.movieCells ∪ extrudedRegion movie X.cut (cutoff - X.cut).toNat X.outgoing.footprint.finsetCells := by
  have hHeight : (((cutoff - X.cut).toNat : ℕ) : ℤ) = cutoff - X.cut := Int.toNat_of_nonneg (sub_nonneg.mpr hLo)
  have hStart : X.outgoing.start ≤ X.cut := by
    unfold cut
    exact le_add_of_nonneg_right (Int.natCast_nonneg _)
  have hArrive : X.arrival ≤ X.arrival + (X.arrivalWidth : ℤ) :=
    le_add_of_nonneg_right (Int.natCast_nonneg _)
  ext u
  simp only [Finset.mem_filter, X.movieCells_mem, PeriodicMovieClip.movieCells,
    Finset.mem_union, mem_extrudedRegion, hHeight]
  constructor
  · rintro ⟨⟨h₁, _, hV⟩, h₂⟩
    by_cases h : u movie < X.cut
    · exact Or.inl ⟨h₁, h, hV⟩
    · exact Or.inr ⟨le_of_not_gt h, by omega, hV⟩
  · rintro (⟨h₁, h₂, hV⟩ | ⟨h₁, h₂, hV⟩)
    · exact ⟨⟨h₁, (show u movie < X.cut from h₂).trans_le (hLo.trans (hHi.trans hArrive)), hV⟩,
        (show u movie < X.cut from h₂).trans_le hLo⟩
    · exact ⟨⟨hStart.trans h₁, by omega, hV⟩, by omega⟩

end StraightMovieBridge

namespace FixedRunParking.UnaryParkingConnectors

variable {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}
  (D : UnaryParkingConnectors (P := P) R C hCount finish minWidth)

theorem original_faces_and_crossing_readback :
    let streams := (Finset.univ.biUnion fun p : ↥I => (D.X p).cells) ∪ (Finset.univ.biUnion fun p => (D.Y p).cells)
    let reserve := streams.filter fun u => start ≤ u movie ∧ u movie < finish
    let crossing := Finset.univ.biUnion fun p : ↥I =>
      extrudedRegion movie (D.X p).cut (start - (D.X p).cut).toNat (source p.val).footprint.finsetCells
    (streams.filter (fun u => u movie < start) =
      (I.biUnion fun p => (source p).movieCells) ∪ crossing) ∧
    (streams.filter (fun u => u movie < finish) =
      ((I.biUnion fun p => (source p).movieCells) ∪ crossing) ∪ reserve) ∧
    (∀ p : ↥I, (M : ℕ) ∣ (start - (D.X p).cut).toNat) := by
  intro streams reserve crossing
  have hSlot (p : ↥I) : unaryOrder I p.val < C.count := hCount.symm ▸ unaryOrder_lt p.property
  have hArrive (p : ↥I) : (D.X p).arrival = (C.cell (unaryOrder I p.val)).lower :=
    congrArg PeriodicMovieClip.start (D.arrivalExact p)
  have hArriveLo (p : ↥I) : start ≤ (D.X p).arrival :=
    (hArrive p).symm ▸ (C.cell_bounds (hSlot p)).1
  have hX (p : ↥I) := (D.X p).prefix_to_cut_readback start (D.beforeCut p) (hArriveLo p)
  have hY : (Finset.univ.biUnion fun p : ↥I => (D.Y p).cells).filter (fun u => u movie < start) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro u hu
    obtain ⟨hRegion, hTime⟩ := Finset.mem_filter.mp hu
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hRegion
    exact (not_lt_of_ge ((D.temporal_bounds p).2.2.trans (((D.Y p).movieCells_mem u).mp hp).1)) hTime
  have hEarly : streams.filter (fun u => u movie < start) =
      (I.biUnion fun p => (source p).movieCells) ∪ crossing := by
    change ((Finset.univ.biUnion fun p : ↥I => (D.X p).cells) ∪
      (Finset.univ.biUnion fun p : ↥I => (D.Y p).cells)).filter (fun u => u movie < start) = _
    rw [Finset.filter_union, hY, Finset.union_empty, Finset.filter_biUnion]
    have he : (Finset.univ.biUnion fun p : ↥I => (D.X p).cells.filter (fun u => u movie < start)) =
        Finset.univ.biUnion (fun p : ↥I => (source p.val).movieCells ∪
          extrudedRegion movie (D.X p).cut (start - (D.X p).cut).toNat (source p.val).footprint.finsetCells) := by
      apply Finset.biUnion_congr rfl
      intro p _
      have h := hX p
      rw [D.Xfoot p, D.sourceExact p] at h
      exact h
    rw [he]
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_univ, crossing, true_and]
    constructor
    · rintro ⟨p, hp | hp⟩
      · exact Or.inl ⟨p.val, p.property, hp⟩
      · exact Or.inr ⟨p, hp⟩
    · rintro (⟨p, hp, h⟩ | ⟨p, h⟩)
      · exact ⟨⟨p, hp⟩, Or.inl h⟩
      · exact ⟨p, Or.inr h⟩
  have hOrder : start ≤ finish := by have h := C.height_cast; omega
  have hDivide : streams.filter (fun u => u movie < finish) =
      streams.filter (fun u => u movie < start) ∪ reserve := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_union, reserve]
    constructor
    · rintro ⟨hu, ht⟩
      exact if h : u movie < start then Or.inl ⟨hu, h⟩ else Or.inr ⟨hu, le_of_not_gt h, ht⟩
    · rintro (⟨hu, ht⟩ | ⟨hu, _, ht⟩)
      · exact ⟨hu, ht.trans_le hOrder⟩
      · exact ⟨hu, ht⟩
  refine ⟨hEarly, hDivide.trans (congrArg (· ∪ reserve) hEarly), ?_⟩
  intro p
  have hp := C.phase (unaryOrder I p.val) (hSlot p).le
  rw [← C.cell_lower (hSlot p), ← hArrive p] at hp
  have hd := Int.modEq_iff_dvd.mp ((D.X p).phase.trans hp)
  apply Int.natCast_dvd_natCast.mp
  simpa only [Int.toNat_of_nonneg (sub_nonneg.mpr (D.beforeCut p))] using hd

end FixedRunParking.UnaryParkingConnectors
end ContinuousRectangleTilings


