-- Prove2me | Definitions.hex_13.hex_cd.Def_RectangleTilingsCapEventOriginalSourceJoin
-- name    : RectangleTilingsCapEventOriginalSourceJoin
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:11:05.545769+00:00
-- url     : https://prove2.me/theorems/13cdae09-c6ec-57a7-b4f8-f07a6583138d
-- title:
--   RectangleTilingsCapEventOriginalSourceJoin

import Mathlib.Data.Finset.Sort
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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_ed.hex_72.Def_RectangleTilingsBackwardEventUnaryParkingJoin
import Definitions.hex_b6.hex_38.Def_RectangleTilingsParkedCrossingArrayJoin
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_f9.hex_25.Def_RectangleTilingsCrossingUnaryParkingJoin
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_df.hex_99.Def_RectangleTilingsBoundaryReflection
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Original cap and backward-event ports retain different literal
source faces in one tagged unary family. The pre-collar reflected
reserve is exactly both original port sets and the cap's straight
crossing; the event-side prefix has zero height. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings
open ProjectedArray
open scoped Classical

def backwardCapEventKeys {M : ℕ+} {movie : Fin 4} {capFace eventFace : ℤ}
    {cu cb eu eb : ℕ} {U V : Finset (Site 4)}
    (cap : LiteralMoviePorts M movie capFace cu cb false U)
    (event : LiteralMoviePorts M movie eventFace eu eb false V) : Finset (Fin cap.count ⊕ Fin event.count) :=
  Finset.univ.disjSum Finset.univ

def backwardCapEventSource {M : ℕ+} {movie : Fin 4} {capFace eventFace : ℤ}
    {cu cb eu eb : ℕ} {U V : Finset (Site 4)}
    (cap : LiteralMoviePorts M movie capFace cu cb false U)
    (event : LiteralMoviePorts M movie eventFace eu eb false V) :
    (Fin cap.count ⊕ Fin event.count) → PeriodicMovieClip M movie :=
  Sum.elim cap.orientedParkingClip event.orientedParkingClip

theorem backwardCapEventSource_originalCover {M : ℕ+} {movie : Fin 4} {capFace eventFace : ℤ}
    {cu cb eu eb : ℕ} {U V : Finset (Site 4)}
    (cap : LiteralMoviePorts M movie capFace cu cb false U)
    (event : LiteralMoviePorts M movie eventFace eu eb false V) :
    reflectRegion movie 0 ((backwardCapEventKeys cap event).biUnion
      fun p => (backwardCapEventSource cap event p).movieCells) = U ∪ V := by
  have hSplit : (backwardCapEventKeys cap event).biUnion
      (fun p => (backwardCapEventSource cap event p).movieCells) =
      (Finset.univ.biUnion fun p => (cap.orientedParkingClip p).movieCells) ∪
        (Finset.univ.biUnion fun p => (event.orientedParkingClip p).movieCells) := by
    ext u
    simp only [backwardCapEventKeys, backwardCapEventSource, Finset.mem_biUnion,
      Finset.mem_disjSum, Finset.mem_union, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, (⟨q, _, rfl⟩ | ⟨q, _, rfl⟩), hu⟩
      · exact Or.inl ⟨q, hu⟩
      · exact Or.inr ⟨q, hu⟩
    · rintro (⟨p, hp⟩ | ⟨p, hp⟩)
      · exact ⟨.inl p, Or.inl ⟨p, rfl⟩, hp⟩
      · exact ⟨.inr p, Or.inr ⟨p, rfl⟩, hp⟩
  rw [hSplit, cap.orientedParkingClip_familyCover, event.orientedParkingClip_familyCover]
  simp only [Bool.false_eq_true, if_false, reflectRegion_union, reflectRegion_involutive]

namespace FixedRunParking.UnaryParkingConnectors

variable {κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {capFace eventFace start finish : ℤ}
  {cu cb eu eb : ℕ} {U V : Finset (Site 4)}
  {cap : LiteralMoviePorts M movie capFace cu cb false U}
  {event : LiteralMoviePorts M movie eventFace eu eb false V}
  {ambient : HalfOpenLatticeBox 3} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ}
  {R : FixedRunParking M movie ambient (backwardCapEventKeys cap event) (backwardCapEventSource cap event) J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = (backwardCapEventKeys cap event).card} {minWidth : ℕ}
  (D : UnaryParkingConnectors (P := P) R C hCount finish minWidth)

theorem originalCapEvent_crossing_readback (hStart : start = -eventFace) (hOrder : eventFace ≤ capFace) :
    let streams := (Finset.univ.biUnion fun p => (D.X p).cells) ∪ (Finset.univ.biUnion fun p => (D.Y p).cells)
    let lanes := Finset.univ.biUnion fun p => (cap.footprint p).finsetCells
    reflectRegion movie 0 (streams.filter (fun u => u movie < start)) =
      (U ∪ V) ∪ extrudedRegion movie eventFace (capFace - eventFace).toNat lanes := by
  intro streams lanes
  let crossing := Finset.univ.biUnion fun p : ↥(backwardCapEventKeys cap event) =>
    extrudedRegion movie (D.X p).cut (start - (D.X p).cut).toNat
      (backwardCapEventSource cap event p.val).footprint.finsetCells
  have hEach (p : ↥(backwardCapEventKeys cap event)) :
      reflectRegion movie 0 (extrudedRegion movie (D.X p).cut (start - (D.X p).cut).toNat
        (backwardCapEventSource cap event p.val).footprint.finsetCells) =
      match p.val with
      | .inl q => extrudedRegion movie eventFace (capFace - eventFace).toNat (cap.footprint q).finsetCells
      | .inr _ => ∅ := by
    have hCut : (D.X p).cut = (backwardCapEventSource cap event p.val).start +
        ((backwardCapEventSource cap event p.val).width : ℤ) := by
      rw [StraightMovieBridge.cut, D.sourceExact p]
    cases hTag : p.val with
    | inl q =>
      have hs : (D.X p).cut = -capFace := by
        rw [hCut, hTag]
        exact cap.orientedParkingClip_end q
      rw [hs, hStart, reflectRegion_movie_extruded]
      have hNat : (-eventFace - -capFace).toNat = (capFace - eventFace).toNat := by congr 1; omega
      rw [hNat]
      have hw := Int.toNat_of_nonneg (sub_nonneg.mpr hOrder)
      change extrudedRegion movie (0 - (-capFace + ((capFace - eventFace).toNat : ℤ)))
        (capFace - eventFace).toNat (cap.footprint q).finsetCells = _
      congr 1
      omega
    | inr q =>
      have hs : (D.X p).cut = -eventFace := by
        rw [hCut, hTag]
        exact event.orientedParkingClip_end q
      rw [hs, hStart, sub_self, Int.toNat_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      have hm := (mem_reflectRegion movie 0 _ u).mp hu
      have ht := (mem_extrudedRegion _ _ _ _ _).mp hm
      omega
  have hCross : reflectRegion movie 0 crossing = extrudedRegion movie eventFace (capFace - eventFace).toNat lanes := by
    rw [show crossing = _ from rfl, reflectRegion_biUnion, extrudedRegion_biUnion]
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, hp⟩
      rw [hEach p] at hp
      cases hTag : p.val with
      | inl q => exact ⟨q, by simpa only [hTag] using hp⟩
      | inr q => simp only [hTag, Finset.notMem_empty] at hp
    · rintro ⟨p, hp⟩
      let q : ↥(backwardCapEventKeys cap event) :=
        ⟨.inl p, Finset.inl_mem_disjSum.mpr (Finset.mem_univ _)⟩
      exact ⟨q, by rw [hEach q]; exact hp⟩
  have hRead := congrArg (reflectRegion movie 0) D.original_faces_and_crossing_readback.1
  rw [reflectRegion_union, backwardCapEventSource_originalCover cap event] at hRead
  change reflectRegion movie 0 (streams.filter (fun u => u movie < start)) = (U ∪ V) ∪ reflectRegion movie 0 crossing at hRead
  rw [hCross] at hRead
  exact hRead

end FixedRunParking.UnaryParkingConnectors
end ContinuousRectangleTilings


