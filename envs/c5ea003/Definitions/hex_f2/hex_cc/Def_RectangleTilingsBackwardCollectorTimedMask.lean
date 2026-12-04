-- Prove2me | Definitions.hex_f2.hex_cc.Def_RectangleTilingsBackwardCollectorTimedMask
-- name    : RectangleTilingsBackwardCollectorTimedMask
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:03:20.028831+00:00
-- url     : https://prove2.me/theorems/f2ccf7fa-38e4-58af-92fb-dbff335abae5
-- title:
--   RectangleTilingsBackwardCollectorTimedMask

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
import Definitions.hex_30.hex_89.Def_RectangleTilingsUnaryParkingWaitingSeed
import Definitions.hex_a8.hex_db.Def_RectangleTilingsBackwardUnaryParkingCharge
import Definitions.hex_fa.hex_a2.Def_RectangleTilingsUnaryParkingOrder
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_df.hex_99.Def_RectangleTilingsBoundaryReflection
import Definitions.hex_65.hex_1c.Def_RectangleTilingsBoundaryRecoderBridgePads
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The unchanged upper connectors and actual collector-facing parked
connectors recover exactly the right outside stream mask. -/

set_option autoImplicit false
set_option maxHeartbeats 8000000
noncomputable section

namespace ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors

open scoped Classical

variable {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
    {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}
    {R : FixedRunParking M movie ambient I source J obstacle gap margin}
    {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}
    (D : UnaryParkingConnectors (P := P) R C hCount finish minWidth)

theorem backwardCollector_readback_on_outside (seam : ℤ) (hSeam : seam ≤ -finish)
    (Y : ↥I → StraightMovieBridge M movie)
    (hCut : ∀ p, (Y p).cut ≤ seam) (hArrival : ∀ p, -finish ≤ (Y p).arrival)
    (hFoot : ∀ p, (Y p).outgoing.footprint = (R.parked p.val).footprint)
    (hOld : ((Finset.univ.biUnion fun p => (Y p).cells).filter (fun u => -finish ≤ u movie)) =
      (reflectRegion movie 0 (Finset.univ.biUnion fun p => (D.Y p).cells)).filter (fun u => -finish ≤ u movie)) :
    let parked := I.biUnion fun p => (R.parked p).footprint.finsetCells
    let previous := (Finset.univ.biUnion fun p => (D.X p).cells) ∪ (Finset.univ.biUnion fun p => (D.Y p).cells)
    let extended := (Finset.univ.biUnion fun p => ((D.X p).reflect 0).cells) ∪
      (Finset.univ.biUnion fun p => (Y p).cells)
    extended.filter (fun u => seam ≤ u movie) =
      reflectRegion movie 0 (previous.filter (fun u => u movie < finish)) ∪
      extrudedRegion movie seam (-finish - seam).toNat parked := by
  intro parked previous extended
  let first := Finset.univ.biUnion fun p => (D.X p).cells
  let old := Finset.univ.biUnion fun p => (D.Y p).cells
  let new := Finset.univ.biUnion fun p => (Y p).cells
  have hX (p : ↥I) : (D.X p).arrival + ((D.X p).arrivalWidth : ℤ) ≤ finish := by
    have ht := congrArg PeriodicMovieClip.start (D.arrivalExact p)
    have hw := congrArg PeriodicMovieClip.width (D.arrivalExact p)
    change (D.X p).arrival = (C.cell (unaryOrder I p.val)).lower at ht
    change (D.X p).arrivalWidth = D.before p at hw
    rw [ht, hw]
    have hk : unaryOrder I p.val < C.count := hCount.symm ▸ unaryOrder_lt p.property
    have hBound := (C.cell_bounds hk).2
    have hWidth := (C.cell (unaryOrder I p.val)).width_cast
    have hSum := Int.ofNat_le.mpr (D.slotWidth p)
    push_cast at hSum
    omega
  have hFirst u (hu : u ∈ reflectRegion movie 0 first) : -finish ≤ u movie := by
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp ((mem_reflectRegion _ _ _ _).mp hu)
    have ht := (((D.X p).mem_cells_iff_interval _).mp hp).2.1.trans_le (hX p)
    rw [show reflectSite movie 0 u movie = 0 - 1 - u movie from Function.update_self _ _ _] at ht
    omega
  have hFirstRead : (Finset.univ.biUnion fun p => ((D.X p).reflect 0).cells) = reflectRegion movie 0 first := by
    rw [reflectRegion_biUnion]
    exact Finset.biUnion_congr rfl (fun p _ => (D.X p).reflect_cells 0)
  have hSplit : extended = reflectRegion movie 0 first ∪ new := by
    change (Finset.univ.biUnion fun p => ((D.X p).reflect 0).cells) ∪ new = _
    rw [hFirstRead]
  have hPrev : previous = first ∪ old := rfl
  have hr : (reflectRegion movie 0 previous).filter (fun u => -finish ≤ u movie) =
      reflectRegion movie 0 first ∪ new.filter (fun u => -finish ≤ u movie) := by
    rw [hPrev, reflectRegion_union, Finset.filter_union, hOld]
    congr 1
    exact Finset.filter_true_of_mem hFirst
  have hOldMask := reflectRegion_filter_before movie 0 finish previous
  rw [zero_sub, hr] at hOldMask
  have hWidth : ((-finish - seam).toNat : ℤ) = -finish - seam := Int.toNat_of_nonneg (sub_nonneg.mpr hSeam)
  have hEnd : seam + (-finish - seam) = -finish := by omega
  rw [hSplit, ← hOldMask]
  ext u
  simp only [Finset.mem_filter, Finset.mem_union, mem_extrudedRegion, hWidth, hEnd]
  constructor
  · rintro ⟨hu | hu, ht⟩
    · exact Or.inl (Or.inl hu)
    · by_cases h : -finish ≤ u movie
      · exact Or.inl (Or.inr ⟨hu, h⟩)
      · obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hu
        have hproj := (((Y p).mem_cells_iff_interval _).mp hp).2.2
        rw [hFoot p] at hproj
        exact Or.inr ⟨ht, lt_of_not_ge h, Finset.mem_biUnion.mpr ⟨p.val, p.property, hproj⟩⟩
  · rintro ((hu | ⟨hu, ht⟩) | ⟨hLower, hUpper, hp⟩)
    · exact ⟨Or.inl hu, hSeam.trans (hFirst u hu)⟩
    · exact ⟨Or.inr hu, hSeam.trans ht⟩
    · obtain ⟨p, hp, hproj⟩ := Finset.mem_biUnion.mp hp
      let q : ↥I := ⟨p, hp⟩
      refine ⟨Or.inr (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, ((Y q).mem_cells_iff_interval _).mpr ?_⟩), hLower⟩
      have hStart : (Y q).outgoing.start ≤ (Y q).cut := le_add_of_nonneg_right (Int.natCast_nonneg _)
      refine ⟨hStart.trans ((hCut q).trans hLower), (hUpper.trans_le (hArrival q)).trans_le
        (le_add_of_nonneg_right (Int.natCast_nonneg _)), ?_⟩
      rw [hFoot q]
      exact hproj

end ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors


