-- Prove2me | Definitions.hex_b9.hex_5c.Def_RectangleTilingsOutsideCellFromParkingPlan
-- name    : RectangleTilingsOutsideCellFromParkingPlan
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T12:03:43.52211+00:00
-- url     : https://prove2.me/theorems/b95c3e29-6051-5a69-b02b-689f761d404d
-- title:
--   RectangleTilingsOutsideCellFromParkingPlan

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
import Definitions.hex_b4.hex_68.Def_RectangleTilingsCollectorResidualAssembly
import Definitions.hex_c9.hex_3a.Def_RectangleTilingsStreamBridgeReadback
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_fc.hex_17.Def_RectangleTilingsTerminalStreamCharge
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_b4.hex_2d.Def_RectangleTilingsUnaryParkingTemporalBounds
import Definitions.hex_4d.hex_ee.Def_RectangleTilingsOrientedUnaryParkingPlan
import Definitions.hex_cd.hex_84.Def_RectangleTilingsCausalOutsideCellReadback
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_fa.hex_a2.Def_RectangleTilingsUnaryParkingOrder
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus

/-! The original and parked bridges in a local plan enter the outside
chronology with their literal lengths, endpoints and reserved cells. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan

open FixedRunParking

variable {κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {face : ℤ} {upper countBound : ℕ} {forward : Bool} {U : Finset (Site 4)}
  {T : LiteralMoviePorts M movie face upper countBound forward U}
  {A : HalfOpenLatticeBox 3} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
  {W : EventInterval} {arrival : ℤ} {gap margin minWidth slotNeed : ℕ}
  (Q : OrientedUnaryParkingPlan (P := P) T A J obstacle W arrival gap margin minWidth slotNeed)
  {lo hi : ℤ} {C : LiteralMovieChronology lo hi M} (k : Fin C.count)
  (hSource : ∀ p, (C.cell k.val).lower ≤ (T.orientedParkingClip p).start)
  (hStart : (C.cell k.val).lower ≤ W.lower) (hEnd : W.upper ≤ (C.cell k.val).upper)
  (hArrival : hi ≤ arrival)

def toOutsideCellBatch : OutsideCellBatch C movie A.finsetCells k where
  count := T.count
  original p := Q.steps.X ⟨p, Finset.mem_univ _⟩
  parked p := Q.steps.Y ⟨p, Finset.mem_univ _⟩
  original_start p := by
    rw [Q.steps.sourceExact]
    exact hSource p
  original_end p := (Q.steps.temporal_bounds ⟨p, Finset.mem_univ _⟩).2.1.trans hEnd
  parked_start p := hStart.trans (Q.steps.temporal_bounds ⟨p, Finset.mem_univ _⟩).2.2
  parked_cut p := by
    rw [Q.steps.afterCut]
    have hIndex : unaryOrder (Finset.univ : Finset (Fin T.count)) p < Q.chronology.count :=
      Q.count.symm ▸ unaryOrder_lt (Finset.mem_univ p)
    exact (Q.chronology.cell_bounds hIndex).2.trans hEnd
  parked_end p := by
    have he := congrArg PeriodicMovieClip.start (Q.steps.parkedExact ⟨p, Finset.mem_univ _⟩)
    change (Q.steps.Y ⟨p, Finset.mem_univ _⟩).arrival = arrival at he
    rwa [he]
  parked_inside p := by
    rw [Q.steps.departingExact]
    exact (Q.parking.nested p (Finset.mem_univ _)).finsetCells_subset

theorem toOutsideCellBatch_source (p : Fin T.count) :
    ((Q.toOutsideCellBatch k hSource hStart hEnd hArrival).original p).outgoing =
      T.orientedParkingClip p := Q.steps.sourceExact ⟨p, Finset.mem_univ _⟩

theorem toOutsideCellBatch_parked (p : Fin T.count) :
    ((Q.toOutsideCellBatch k hSource hStart hEnd hArrival).parked p).outgoing.footprint =
      (Q.parking.parked p).footprint := by
  change (Q.steps.Y ⟨p, Finset.mem_univ _⟩).outgoing.footprint = _
  rw [Q.steps.departingExact]
  rfl

theorem toOutsideCellBatch_positive (p : Fin T.count) :
    FiniteRegionTiling P ((Q.toOutsideCellBatch k hSource hStart hEnd hArrival).original p).cells ∧
      FiniteRegionTiling P ((Q.toOutsideCellBatch k hSource hStart hEnd hArrival).parked p).cells :=
  ⟨Q.steps.Xpositive ⟨p, Finset.mem_univ _⟩, Q.steps.Ypositive ⟨p, Finset.mem_univ _⟩⟩



end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan


