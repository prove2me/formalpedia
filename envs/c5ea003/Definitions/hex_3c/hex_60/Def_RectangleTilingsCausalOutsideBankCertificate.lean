-- Prove2me | Definitions.hex_3c.hex_60.Def_RectangleTilingsCausalOutsideBankCertificate
-- name    : RectangleTilingsCausalOutsideBankCertificate
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T12:37:14.37859+00:00
-- url     : https://prove2.me/theorems/3c60b987-4cd8-53da-8cf9-c1f6bff857fc
-- title:
--   RectangleTilingsCausalOutsideBankCertificate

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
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
import Definitions.hex_54.hex_e8.Def_RectangleTilingsUnaryParkingChargeLedger
import Definitions.hex_b9.hex_5c.Def_RectangleTilingsOutsideCellFromParkingPlan
import Definitions.hex_4b.hex_d6.Def_RectangleTilingsReflectedRegionCharge
import Definitions.hex_52.hex_00.Def_RectangleTilingsArrayMovieReflection
import Definitions.hex_82.hex_5d.Def_RectangleTilingsStartingCollarFamilyCharge
import Definitions.hex_b4.hex_68.Def_RectangleTilingsCollectorResidualAssembly
import Definitions.hex_c9.hex_3a.Def_RectangleTilingsStreamBridgeReadback
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_fc.hex_17.Def_RectangleTilingsTerminalStreamCharge
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_1d.hex_e3.Def_RectangleTilingsUnaryParkedCollectorArrivals
import Definitions.hex_a9.hex_7d.Def_RectangleTilingsCausalOutsideBank
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_cd.hex_84.Def_RectangleTilingsCausalOutsideCellReadback
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_fa.hex_a2.Def_RectangleTilingsUnaryParkingOrder
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_4d.hex_ee.Def_RectangleTilingsOrientedUnaryParkingPlan
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands

/-! A local parking proof records its addresses, geometry and true
charges. The causal chronology preserves those certificates verbatim. -/

set_option autoImplicit false
set_option maxHeartbeats 5100000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

open scoped Classical BigOperators

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  {C : LiteralMovieChronology start finish M} {A : HalfOpenLatticeBox 3}
  {τ κ : Type} {mesh : ℕ+} {phase : Site 3}
  {I : Finset τ} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3}
  {side gap margin ports : ℕ} {P : Finset (Box 4)}

structure FixedBankCertificate
    (L : PreselectedTransverseLanes mesh phase A I J O side gap margin)
    (address : Fin C.count × Fin ports ↪ τ) {k : Fin C.count}
    (B : OutsideCellBatch C movie A.finsetCells k) where
  count_le : B.count ≤ ports
  key_mem : ∀ p : Fin B.count, address (k, p.castLE count_le) ∈ I
  parked_in_bank : ∀ p : Fin B.count, (B.parked p).outgoing.footprint.IsNestedIn
    (L.box (address (k, p.castLE count_le), (B.parked p).outgoing.normal))
  parked_shape : ∀ p : Fin B.count, ∃ shift : Site 3,
    shift (B.original p).outgoing.normal = 0 ∧
      (B.parked p).outgoing.normal = (B.original p).outgoing.normal ∧
      (B.parked p).outgoing.footprint = ((B.original p).outgoing.translateFootprint shift).footprint
  original_inside : ∀ p : Fin B.count, (B.original p).outgoing.footprint.finsetCells ⊆ A.finsetCells
  original_avoids_bank : ∀ p : Fin B.count, ∀ q ∈ I, ∀ n,
    Disjoint (L.box (q, n)).finsetCells (B.original p).outgoing.footprint.finsetCells
  original_pairwise : Pairwise fun p q : Fin B.count =>
    Disjoint (B.original p).outgoing.footprint.finsetCells (B.original q).outgoing.footprint.finsetCells
  original_positive : ∀ p : Fin B.count, FiniteRegionTiling P (B.original p).cells
  parked_positive : ∀ p : Fin B.count, FiniteRegionTiling P (B.parked p).cells
  parked_phase : ∀ p : Fin B.count, (B.parked p).cut ≡ finish [ZMOD (M : ℤ)]
  true_charge : ∀ p : Fin B.count,
    finiteRegionCharge P (B.parked p).outgoing.movieCells = finiteRegionCharge P (B.original p).outgoing.movieCells

def FixedBankCertificate.empty
    (L : PreselectedTransverseLanes mesh phase A I J O side gap margin)
    (address : Fin C.count × Fin ports ↪ τ) (k : Fin C.count) :
    FixedBankCertificate (P := P) L address (OutsideCellBatch.empty (movie := movie) k) where
  count_le := Nat.zero_le _
  key_mem p := Fin.elim0 p
  parked_in_bank p := Fin.elim0 p
  parked_shape p := Fin.elim0 p
  original_inside p := Fin.elim0 p
  original_avoids_bank p := Fin.elim0 p
  original_pairwise p := Fin.elim0 p
  original_positive p := Fin.elim0 p
  parked_positive p := Fin.elim0 p
  parked_phase p := Fin.elim0 p
  true_charge p := Fin.elim0 p

open FixedRunParking in
def FixedBankCertificate.ofParkingPlan
    (L : PreselectedTransverseLanes mesh phase A I J O side gap margin)
    (address : Fin C.count × Fin ports ↪ τ) (k : Fin C.count)
    {face : ℤ} {upper bound : ℕ} {forward : Bool} {U : Finset (Site 4)}
    (T : LiteralMoviePorts M movie face upper bound forward U) (hPorts : T.count ≤ ports)
    {W : EventInterval} {arrival : ℤ} {minWidth slotNeed : ℕ}
    (Q : LiteralMoviePorts.OrientedUnaryParkingPlan (P := P) T A J O W arrival gap margin minWidth slotNeed)
    (hSource : ∀ p, (C.cell k.val).lower ≤ (T.orientedParkingClip p).start)
    (hStart : (C.cell k.val).lower ≤ W.lower) (hEnd : W.upper ≤ (C.cell k.val).upper)
    (hArrival : finish ≤ arrival) (hPhase : W.upper ≡ finish [ZMOD (M : ℤ)])
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (hKey : ∀ p : Fin T.count, address (k, p.castLE hPorts) ∈ I)
    (hDest : ∀ p : Fin T.count, (Q.parking.parked p).footprint.IsNestedIn
      (L.box (address (k, p.castLE hPorts), (Q.steps.Y ⟨p, Finset.mem_univ _⟩).outgoing.normal)))
    (hInside : ∀ p, (T.orientedParkingClip p).footprint.finsetCells ⊆ A.finsetCells)
    (hAway : ∀ p q, q ∈ I → ∀ n,
      Disjoint (L.box (q, n)).finsetCells (T.orientedParkingClip p).footprint.finsetCells)
    (hPair : Pairwise fun p q => Disjoint (T.orientedParkingClip p).footprint.finsetCells
      (T.orientedParkingClip q).footprint.finsetCells) :
    FixedBankCertificate (P := P) L address (Q.toOutsideCellBatch k hSource hStart hEnd hArrival) where
  count_le := hPorts
  key_mem := hKey
  parked_in_bank p := by rw [Q.toOutsideCellBatch_parked]; exact hDest p
  parked_shape p := by
    rw [Q.toOutsideCellBatch_source, Q.toOutsideCellBatch_parked]
    refine ⟨Q.parking.shift p, Q.parking.normal_fixed p (Finset.mem_univ _), ?_, rfl⟩
    change (Q.steps.Y ⟨p, Finset.mem_univ _⟩).outgoing.normal = (T.orientedParkingClip p).normal
    rw [Q.steps.departingExact]
    rfl
  original_inside p := by rw [Q.toOutsideCellBatch_source]; exact hInside p
  original_avoids_bank p q hq n := by rw [Q.toOutsideCellBatch_source]; exact hAway p q hq n
  original_pairwise := by
    intro p q hne
    rw [Q.toOutsideCellBatch_source, Q.toOutsideCellBatch_source]
    exact hPair hne
  original_positive p := (Q.toOutsideCellBatch_positive k hSource hStart hEnd hArrival p).1
  parked_positive p := (Q.toOutsideCellBatch_positive k hSource hStart hEnd hArrival p).2
  parked_phase p := by
    change (Q.steps.Y ⟨p, Finset.mem_univ _⟩).cut ≡ finish [ZMOD (M : ℤ)]
    rw [Q.steps.afterCut]
    have hk : unaryOrder (Finset.univ : Finset (Fin T.count)) p < Q.chronology.count :=
      Q.count.symm ▸ unaryOrder_lt (Finset.mem_univ p)
    rw [Q.chronology.cell_upper hk]
    have hW := Q.chronology.phase Q.chronology.count le_rfl
    rw [Q.chronology.final] at hW
    exact (Q.chronology.phase _ (Nat.succ_le_of_lt hk)).trans (hW.symm.trans hPhase)
  true_charge p := by
    change finiteRegionCharge P (Q.steps.Y ⟨p, Finset.mem_univ _⟩).outgoing.movieCells = _
    rw [Q.toOutsideCellBatch_source]
    exact (Q.steps.exact_parked_charges hP hM ⟨p, Finset.mem_univ _⟩).1

variable {L : PreselectedTransverseLanes mesh phase A I J O side gap margin}
  {address : Fin C.count × Fin ports ↪ τ}
  {D : ∀ k : Fin C.count, OutsideCellBatch C movie A.finsetCells k}
  (certificate : ∀ k : Fin C.count, FixedBankCertificate (P := P) L address (D k))

def FixedBankCertificate.familyKey : Key D ↪ τ :=
  (bankSlot D le_rfl (fun k => (certificate k).count_le)).trans address





end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch


