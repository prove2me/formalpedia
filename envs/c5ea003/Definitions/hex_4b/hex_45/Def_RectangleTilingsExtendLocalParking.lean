-- Prove2me | Definitions.hex_4b.hex_45.Def_RectangleTilingsExtendLocalParking
-- name    : RectangleTilingsExtendLocalParking
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T12:43:18.85999+00:00
-- url     : https://prove2.me/theorems/4b456baa-1dbf-5eba-8a3a-d8b28beb67de
-- title:
--   RectangleTilingsExtendLocalParking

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
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_1d.hex_e3.Def_RectangleTilingsUnaryParkedCollectorArrivals
import Definitions.hex_36.hex_7e.Def_RectangleTilingsOutsideCellParkingMask
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_4d.hex_ee.Def_RectangleTilingsOrientedUnaryParkingPlan
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips

/-! The positive local parking collar keeps its exact reserve when the
same parked lanes extend to the outside edge. -/

set_option autoImplicit false
set_option maxHeartbeats 6300000
noncomputable section

namespace ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors

open scoped Classical

variable {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {A : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}
  {R : FixedRunParking M movie A I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}
  (E : UnaryParkingConnectors (P := P) R C hCount finish minWidth)
  (later : ℤ) (hTime : finish ≤ later) (hPhase : finish ≡ later [ZMOD (M : ℤ)])

 theorem arrival_eq (p : ↥I) : (E.Y p).arrival = finish :=
  congrArg PeriodicMovieClip.start (E.parkedExact p)

def laterBridge (p : ↥I) : StraightMovieBridge M movie :=
  (E.Y p).withLaterArrival later ((E.arrival_eq p).symm ▸ hTime) ((E.arrival_eq p).symm ▸ hPhase)



def extendArrival (hPositive : ∀ p, FiniteRegionTiling P (E.laterBridge later hTime hPhase p).cells) :
    UnaryParkingConnectors (P := P) R C hCount later minWidth where
  before := E.before
  after := E.after
  finalWidth := E.finalWidth
  widths := E.widths
  slotWidth := E.slotWidth
  pairPeriod := E.pairPeriod
  X := E.X
  Y := E.laterBridge later hTime hPhase
  sourceExact := E.sourceExact
  arrivalExact := E.arrivalExact
  departingExact := E.departingExact
  parkedExact p := by
    have hw : (E.Y p).arrivalWidth = E.finalWidth p := congrArg PeriodicMovieClip.width (E.parkedExact p)
    change (E.Y p).outgoing.atFace later (E.Y p).arrivalWidth = (R.parked p.val).atFace later (E.finalWidth p)
    rw [hw]
    exact congrArg (fun S => S.atFace later (E.finalWidth p)) (E.parkedExact p)
  afterCut := E.afterCut
  beforeCut := E.beforeCut
  finalCut := fun _ => hTime
  Xpositive := E.Xpositive
  Ypositive := hPositive

end ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan

open scoped Classical

variable {κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {face : ℤ} {upper countBound : ℕ} {forward : Bool} {U : Finset (Site 4)}
  {T : LiteralMoviePorts M movie face upper countBound forward U}
  {A : HalfOpenLatticeBox 3} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
  {W : EventInterval} {gap margin minWidth slotNeed : ℕ}
  (Q : OrientedUnaryParkingPlan (P := P) T A J obstacle W W.upper gap margin minWidth slotNeed)
  (later : ℤ) (hTime : W.upper ≤ later) (hPhase : W.upper ≡ later [ZMOD (M : ℤ)])
  (hPositive : ∀ p, FiniteRegionTiling P (Q.steps.laterBridge later hTime hPhase p).cells)

def extendArrival : OrientedUnaryParkingPlan (P := P) T A J obstacle W later gap margin minWidth slotNeed where
  parking := Q.parking
  chronology := Q.chronology
  count := Q.count
  steps := Q.steps.extendArrival later hTime hPhase hPositive
  slot_width := Q.slot_width
  source_end := Q.source_end





end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan


