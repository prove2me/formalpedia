-- Prove2me | Definitions.hex_cd.hex_84.Def_RectangleTilingsCausalOutsideCellReadback
-- name    : RectangleTilingsCausalOutsideCellReadback
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:22:16.422549+00:00
-- url     : https://prove2.me/theorems/cd843934-7f81-5c27-a22b-8e11f0f70b9e
-- title:
--   RectangleTilingsCausalOutsideCellReadback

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
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_9d.hex_e2.Def_RectangleTilingsSpatialArrayStages
import Definitions.hex_5e.hex_fa.Def_RectangleTilingsRightEdgeStageSources
import Definitions.hex_b4.hex_68.Def_RectangleTilingsCollectorResidualAssembly
import Definitions.hex_c9.hex_3a.Def_RectangleTilingsStreamBridgeReadback
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_fc.hex_17.Def_RectangleTilingsTerminalStreamCharge
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_b4.hex_2d.Def_RectangleTilingsUnaryParkingTemporalBounds
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling

/-! Chronological assembly of literal batches chosen during construction.
Previous batches occupy only their parked columns and later batches do
not enter the present slab. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical BigOperators

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  (C : LiteralMovieChronology start finish M)

structure OutsideCellBatch (movie : Fin 4) (base : Finset (Site 3)) (k : Fin C.count) where
  count : ℕ
  original : Fin count → StraightMovieBridge M movie
  parked : Fin count → StraightMovieBridge M movie
  original_start : ∀ p, (C.cell k.val).lower ≤ (original p).outgoing.start
  original_end : ∀ p, (original p).arrival + ((original p).arrivalWidth : ℤ) ≤ (C.cell k.val).upper
  parked_start : ∀ p, (C.cell k.val).lower ≤ (parked p).outgoing.start
  parked_cut : ∀ p, (parked p).cut ≤ (C.cell k.val).upper
  parked_end : ∀ p, finish ≤ (parked p).arrival
  parked_inside : ∀ p, (parked p).outgoing.footprint.finsetCells ⊆ base

namespace OutsideCellBatch

variable {C} {base : Finset (Site 3)}

def empty (k : Fin C.count) : OutsideCellBatch C movie base k where
  count := 0
  original := Fin.elim0
  parked := Fin.elim0
  original_start p := Fin.elim0 p
  original_end p := Fin.elim0 p
  parked_start p := Fin.elim0 p
  parked_cut p := Fin.elim0 p
  parked_end p := Fin.elim0 p
  parked_inside p := Fin.elim0 p

variable (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)

abbrev Key := Σ k : Fin C.count, Fin (D k).count

def originalAt (p : Key D) : StraightMovieBridge M movie := (D p.1).original p.2

def parkedAt (p : Key D) : StraightMovieBridge M movie := (D p.1).parked p.2

def fullWorld (physical : Finset (Site 4)) : Finset (Site 4) :=
  physical ∪ Finset.univ.biUnion (fun p : Key D => (originalAt D p).cells ∪ (parkedAt D p).cells)

def parkedFootprint {k : Fin C.count} (batch : OutsideCellBatch C movie base k) : Finset (Site 3) :=
  Finset.univ.biUnion (fun p => (batch.parked p).outgoing.footprint.finsetCells)

def priorFootprint (k : ℕ) : Finset (Site 3) :=
  ((Finset.univ : Finset (Fin C.count)).filter (fun p => p.val < k)).biUnion
    (fun p => parkedFootprint (D p))

theorem priorFootprint_keys (k : ℕ) :
    priorFootprint D k =
      ((Finset.univ : Finset (Key D)).filter (fun p => p.1.val < k)).biUnion
        (fun p => (parkedAt D p).outgoing.footprint.finsetCells) := by
  classical
  ext u
  simp only [priorFootprint, parkedFootprint, parkedAt, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, p, hp⟩
    exact ⟨⟨j, p⟩, hj, hp⟩
  · rintro ⟨⟨j, p⟩, hj, hp⟩
    exact ⟨j, hj, p, hp⟩



def bornRegion (k : ℕ) : Finset (Site 4) :=
  ((Finset.univ : Finset (Key D)).filter (fun p => p.1.val = k)).biUnion
    (fun p => (originalAt D p).cells ∪ (parkedAt D p).cells)

def slit (k : ℕ) : Finset (Site 4) :=
  extrudedRegion movie (C.cell k).lower (C.cell k).width base

def localWorld (physical : Finset (Site 4)) (k : ℕ) : Finset (Site 4) :=
  physical ∪ (extrudedRegion movie (C.cell k).lower (C.cell k).width (priorFootprint D k) ∪ bornRegion D k)









end OutsideCellBatch
end ContinuousRectangleTilings.ProjectedArray


