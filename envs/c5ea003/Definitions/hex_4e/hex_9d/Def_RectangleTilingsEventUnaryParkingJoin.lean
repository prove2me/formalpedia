-- Prove2me | Definitions.hex_4e.hex_9d.Def_RectangleTilingsEventUnaryParkingJoin
-- name    : RectangleTilingsEventUnaryParkingJoin
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:57:57.760574+00:00
-- url     : https://prove2.me/theorems/4e9d5b43-842c-5d3a-ae32-e3d1ca3f6383
-- title:
--   RectangleTilingsEventUnaryParkingJoin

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
import Definitions.hex_d8.hex_f8.Def_RectangleTilingsUnaryParkingExactBoundaries
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Join the actual event emission and its periodic parking segment.
All reserved stream cells before the parked arrival belong to the
literal positive connector inventory. -/

set_option autoImplicit false
set_option maxHeartbeats 5500000
noncomputable section

namespace ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors

open ProjectedArray
open scoped Classical

variable {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}
  (D : UnaryParkingConnectors (P := P) R C hCount finish minWidth)

theorem emission_and_interior_readback
    (hFace : ∀ p ∈ I, (source p).start + ((source p).width : ℤ) = start) :
    let streams := (Finset.univ.biUnion fun p : ↥I => (D.X p).cells) ∪ (Finset.univ.biUnion fun p => (D.Y p).cells)
    let reserve := streams.filter fun u => start ≤ u movie ∧ u movie < finish
    streams.filter (fun u => u movie < finish) = (I.biUnion fun p => (source p).movieCells) ∪ reserve := by
  intro streams reserve
  have he := D.exact_boundary_connectors hFace
  change streams = ((I.biUnion fun p => (source p).movieCells) ∪ reserve) ∪
    (Finset.univ.biUnion fun p : ↥I => ((R.parked p.val).atFace finish (D.finalWidth p)).movieCells) at he
  let S := I.biUnion (fun p => (source p).movieCells)
  let A := Finset.univ.biUnion (fun p : ↥I => ((R.parked p.val).atFace finish (D.finalWidth p)).movieCells)
  have hs (u : Site 4) (hu : u ∈ S) : u movie < finish := by
    dsimp only [S] at hu
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hu
    have ht := ((mem_extrudedRegion _ _ _ _ _).mp hx).2.1
    have hn : (0 : ℤ) ≤ C.height := Int.natCast_nonneg _
    have hc := C.height_cast
    change u movie < (source p).start + ((source p).width : ℤ) at ht
    rw [hFace p hp] at ht
    omega
  have ha (u : Site 4) (hu : u ∈ A) : finish ≤ u movie := by
    dsimp only [A] at hu
    obtain ⟨p, _, hx⟩ := Finset.mem_biUnion.mp hu
    exact ((mem_extrudedRegion _ _ _ _ _).mp hx).1
  ext u
  constructor
  · intro hu
    obtain ⟨hIn, ht⟩ := Finset.mem_filter.mp hu
    rw [he] at hIn
    rcases Finset.mem_union.mp hIn with h | h
    · exact h
    · exact (not_lt_of_ge (ha u h) ht).elim
  · intro hu
    refine Finset.mem_filter.mpr ⟨he.symm ▸ Finset.mem_union_left _ hu, ?_⟩
    rcases Finset.mem_union.mp hu with h | h
    · exact hs u h
    · exact (Finset.mem_filter.mp h).2.2



end ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors


