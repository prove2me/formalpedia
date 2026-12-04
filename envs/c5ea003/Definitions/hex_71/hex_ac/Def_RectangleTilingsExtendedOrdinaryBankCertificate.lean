-- Prove2me | Definitions.hex_71.hex_ac.Def_RectangleTilingsExtendedOrdinaryBankCertificate
-- name    : RectangleTilingsExtendedOrdinaryBankCertificate
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T13:01:35.023204+00:00
-- url     : https://prove2.me/theorems/71ac884d-e4b9-52c5-978c-235feed1f1ea
-- title:
--   RectangleTilingsExtendedOrdinaryBankCertificate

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
import Definitions.hex_4b.hex_45.Def_RectangleTilingsExtendLocalParking
import Definitions.hex_17.hex_1d.Def_RectangleTilingsOrdinaryParkingCertificates
import Definitions.hex_49.hex_35.Def_RectangleTilingsOrdinaryBridgeOwnership
import Definitions.hex_fa.hex_a2.Def_RectangleTilingsUnaryParkingOrder
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_b9.hex_5c.Def_RectangleTilingsOutsideCellFromParkingPlan
import Definitions.hex_4d.hex_ee.Def_RectangleTilingsOrientedUnaryParkingPlan
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_3c.hex_60.Def_RectangleTilingsCausalOutsideBankCertificate
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! A genuine short recoding collar retains its certified bank destination
when its parked connector is extended to the half's literal center cut. -/
set_option autoImplicit false
set_option maxHeartbeats 6900000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan

open OutsideCellBatch
open scoped Classical

variable {τ κ : Type} {P : Finset (Box 4)} {M mesh : ℕ+} {movie : Fin 4}
  {phase : Site 3} {A : HalfOpenLatticeBox 3} {I : Finset τ} {J : Finset κ}
  {O : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
  (L : PreselectedTransverseLanes mesh phase A I J O side gap margin)
  {face : ℤ} {upper countBound : ℕ} {forward : Bool} {U : Finset (Site 4)}
  {T : LiteralMoviePorts M movie face upper countBound forward U}
  {W : EventInterval} {minWidth slotNeed : ℕ}
  (Q : OrientedUnaryParkingPlan (P := P) T A J O W W.upper gap margin minWidth slotNeed)
  {lo hi : ℤ} {C : LiteralMovieChronology lo hi M} {ports : ℕ}
  (address : Fin C.count × Fin ports ↪ τ) (k : Fin C.count)
  (hCount : T.count ≤ ports)

def extended_fixedBankCertificate
    (hTime : W.upper ≤ hi) (hPhase : W.upper ≡ hi [ZMOD (M : ℤ)])
    (hPositive : ∀ p, FiniteRegionTiling P (Q.steps.laterBridge hi hTime hPhase p).cells)
    (hSource : ∀ p, (C.cell k.val).lower ≤ (T.orientedParkingClip p).start)
    (hStart : (C.cell k.val).lower ≤ W.lower) (hEnd : W.upper ≤ (C.cell k.val).upper)
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (hKey : ∀ p : Fin T.count, address (k, p.castLE hCount) ∈ I)
    (hDest : ∀ p : Fin T.count, (Q.parking.parked p).footprint.IsNestedIn
      (L.box (address (k, p.castLE hCount), (T.orientedParkingClip p).normal)))
    (hInside : ∀ p, (T.orientedParkingClip p).footprint.finsetCells ⊆ A.finsetCells)
    (hAway : ∀ p q, q ∈ I → ∀ n,
      Disjoint (L.box (q, n)).finsetCells (T.orientedParkingClip p).footprint.finsetCells)
    (hPair : Pairwise fun p q => Disjoint (T.orientedParkingClip p).footprint.finsetCells
      (T.orientedParkingClip q).footprint.finsetCells) :
    FixedBankCertificate (P := P) L address
      ((Q.extendArrival hi hTime hPhase hPositive).toOutsideCellBatch k hSource hStart hEnd le_rfl) := by
  let R := Q.extendArrival hi hTime hPhase hPositive
  apply FixedBankCertificate.ofParkingPlan L address k T hCount R hSource hStart hEnd le_rfl
    hPhase hP hM hKey _ hInside hAway hPair
  intro p
  rw [R.steps.departingExact]
  change (Q.parking.parked p).footprint.IsNestedIn
    (L.box (address (k, p.castLE hCount), (Q.parking.parked p).normal))
  exact hDest p




end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan


