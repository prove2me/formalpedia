-- Prove2me | Definitions.hex_68.hex_a4.Def_RectangleTilingsInitialParkedWorld
-- name    : RectangleTilingsInitialParkedWorld
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:17:58.544347+00:00
-- url     : https://prove2.me/theorems/68a456a5-f599-5f53-b2ee-cb9bf55becf8
-- title:
--   RectangleTilingsInitialParkedWorld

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
import Definitions.hex_bf.hex_33.Def_RectangleTilingsForwardSuffixGapReadback
import Definitions.hex_c9.hex_3a.Def_RectangleTilingsStreamBridgeReadback
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! A finished cap or cap-adjacent event contributes its actual parked
columns throughout the later outside movie. -/

set_option autoImplicit false
set_option maxHeartbeats 5300000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge

open ProjectedArray
open scoped Classical

variable {ι : Type} {M : ℕ+} {movie : Fin 4}

theorem initialParkedWorld_stationary (I : Finset ι) (X Y : ι → StraightMovieBridge M movie)
    (handoff finish : ℤ) (base : Finset (Site 3))
    (hDone : ∀ p ∈ I, (X p).arrival + ((X p).arrivalWidth : ℤ) < handoff)
    (hStart : ∀ p ∈ I, (Y p).outgoing.start < handoff)
    (hFinish : ∀ p ∈ I, finish ≤ (Y p).arrival)
    (hInside : ∀ p ∈ I, (Y p).outgoing.footprint.finsetCells ⊆ base)
    (lo : ℤ) (height : ℕ) (hLo : handoff ≤ lo) (hHi : lo + (height : ℤ) ≤ finish) :
    let world := I.biUnion (fun p => (X p).cells ∪ (Y p).cells)
    let lanes := I.biUnion (fun p => (Y p).outgoing.footprint.finsetCells)
    maskedMovieSlice movie (lo - 1) world base = lanes ∧
      world ∩ extrudedRegion movie lo height base = extrudedRegion movie lo height lanes := by
  intro world lanes
  have hLaneInside : lanes ⊆ base := Finset.biUnion_subset.mpr hInside
  have hAt (z : ℤ) (hz : handoff - 1 ≤ z) (hu : z < finish) (x : Site 3) :
      movie.insertNth z x ∈ world ↔ x ∈ lanes := by
    simp only [world, lanes, Finset.mem_biUnion, Finset.mem_union]
    constructor
    · rintro ⟨p, hp, hX | hY⟩
      · have ht := (((X p).movieCells_mem _).mp hX).2.1
        simp only [Fin.insertNth_apply_same] at ht
        have h := hDone p hp
        omega
      · have ht := (((Y p).movieCells_mem _).mp hY).2.2
        simp only [Fin.removeNth_insertNth] at ht
        exact ⟨p, hp, ht⟩
    · rintro ⟨p, hp, hx⟩
      refine ⟨p, hp, Or.inr (((Y p).movieCells_mem _).mpr ?_)⟩
      simp only [Fin.insertNth_apply_same, Fin.removeNth_insertNth]
      have hW := Int.natCast_nonneg (Y p).arrivalWidth
      have hl := hStart p hp
      have hh := hFinish p hp
      exact ⟨by omega, by omega, hx⟩
  refine ⟨?_, ?_⟩
  · have h := Int.natCast_nonneg height
    ext x
    simp only [maskedMovieSlice, Finset.mem_inter, mem_projectedRegionSlice, hAt (lo - 1) (by omega) (by omega)]
    exact and_iff_left_of_imp (fun hx => hLaneInside hx)
  · ext u
    simp only [Finset.mem_inter, mem_extrudedRegion]
    have hSite (hl : lo ≤ u movie) (hh : u movie < lo + (height : ℤ)) :
        u ∈ world ↔ movie.removeNth u ∈ lanes := by
      simpa only [Fin.insertNth_removeNth, Function.update_eq_self] using
        hAt (u movie) (by omega) (hh.trans_le hHi) (movie.removeNth u)
    constructor
    · rintro ⟨hx, hl, hh, _⟩
      exact ⟨hl, hh, (hSite hl hh).mp hx⟩
    · rintro ⟨hl, hh, hFoot⟩
      exact ⟨(hSite hl hh).mpr hFoot, hl, hh, hLaneInside hFoot⟩

end ContinuousRectangleTilings.StraightMovieBridge


