-- Prove2me | Definitions.hex_bb.hex_55.Def_RectangleTilingsBilateralMachineUnaryParking
-- name    : RectangleTilingsBilateralMachineUnaryParking
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T12:02:51.454477+00:00
-- url     : https://prove2.me/theorems/bb553360-e934-56b0-93ce-82f79ff6456f
-- title:
--   RectangleTilingsBilateralMachineUnaryParking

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
import Definitions.hex_2c.hex_8c.Def_RectangleTilingsActualScheduledParkingConnectors
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_4d.hex_ee.Def_RectangleTilingsOrientedUnaryParkingPlan
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_44.hex_51.Def_RectangleTilingsMachineRecodingTiming
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The actual centered machine faces determine the keys and clocks of
both unary parking collars. Empty families retain their literal widths. -/

set_option autoImplicit false
set_option maxHeartbeats 5500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

structure BilateralMachineUnaryParking {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {start : ℤ} {H middle collar center leftWidth rightWidth leftBound rightBound : ℕ}
    {FL FR : Finset (Site 4)} {κ : Type}
    (Q : MachineRecodingTiming M start H middle collar center)
    (L : LiteralMoviePorts M movie (start + (H : ℤ)) leftWidth leftBound true FL)
    (R : LiteralMoviePorts M movie (start + ((H + middle : ℕ) : ℤ)) rightWidth rightBound false FR)
    (A : HalfOpenLatticeBox 3) (J : Finset κ) (obstacle : κ → HalfOpenLatticeBox 3)
    (gap margin minWidth slotNeed : ℕ) where
  left : FixedRunParking M movie A Finset.univ L.orientedParkingClip J obstacle gap margin
  right : FixedRunParking M movie A Finset.univ R.orientedParkingClip J obstacle gap margin
  separated : ∀ p q, (left.parked p).footprint.SeparatedBy (right.parked q).footprint (gap : ℤ)
  leftClearsRightSource : ∀ p q,
    (left.parked p).footprint.SeparatedBy (R.orientedParkingClip q).footprint (gap : ℤ)
  rightClearsLeftSource : ∀ p q,
    (right.parked q).footprint.SeparatedBy (L.orientedParkingClip p).footprint (gap : ℤ)
  leftPlan : 0 < L.count →
    ∃ plan : LiteralMoviePorts.OrientedUnaryParkingPlan (P := P) L A J obstacle Q.left
      Q.left.upper gap margin minWidth slotNeed, plan.parking = left
  rightPlan : 0 < R.count →
    ∃ plan : LiteralMoviePorts.OrientedUnaryParkingPlan (P := P) R A J obstacle (Q.right.movieOriented false)
      (Q.right.movieOriented false).upper gap margin minWidth slotNeed, plan.parking = right





end ContinuousRectangleTilings.ProjectedArray


