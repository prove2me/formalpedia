-- Prove2me | Definitions.hex_38.hex_b6.Def_RectangleTilingsOwnedBankOrdinaryRecoding
-- name    : RectangleTilingsOwnedBankOrdinaryRecoding
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T13:19:12.634406+00:00
-- url     : https://prove2.me/theorems/38b64aa3-e65d-5187-ac49-2cb6a74e53e4
-- title:
--   RectangleTilingsOwnedBankOrdinaryRecoding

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
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_4f.hex_9d.Def_RectangleTilingsOrdinaryRegistryBankClearance
import Definitions.hex_37.hex_b1.Def_RectangleTilingsCausalOutsideConstruction
import Definitions.hex_36.hex_7e.Def_RectangleTilingsOutsideCellParkingMask
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_9d.hex_e2.Def_RectangleTilingsSpatialArrayStages
import Definitions.hex_59.hex_01.Def_RectangleTilingsCausalOutsideWaiting
import Definitions.hex_79.hex_96.Def_RectangleTilingsOrdinaryBankRecodingPlan
import Definitions.hex_d3.hex_17.Def_RectangleTilingsWallCompiledLiteralCohorts
import Definitions.hex_73.hex_e7.Def_RectangleTilingsSourceIndependentParking
import Definitions.hex_c1.hex_90.Def_RectangleTilingsMachineEmitterUnaryGeometry
import Definitions.hex_24.hex_ec.Def_RectangleTilingsOrdinarySourcePartition
import Definitions.hex_0d.hex_dc.Def_RectangleTilingsRecodingSourceClearance
import Definitions.hex_bf.hex_33.Def_RectangleTilingsForwardSuffixGapReadback
import Definitions.hex_91.hex_02.Def_RectangleTilingsRealizedScheduledEventReadback
import Definitions.hex_c3.hex_8c.Def_RectangleTilingsRunCollectorOrientation
import Definitions.hex_e0.hex_cc.Def_RectangleTilingsScheduledRunOwnerUniqueness
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_62.hex_08.Def_RectangleTilingsRunPortSupportGroups
import Definitions.hex_a4.hex_4e.Def_RectangleTilingsProtectedRunBatchReadback
import Definitions.hex_97.hex_33.Def_RectangleTilingsProtectedRunBatchParkingKeys
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_d4.hex_f0.Def_RectangleTilingsEventRecodingProjectedCharge
import Definitions.hex_4b.hex_45.Def_RectangleTilingsExtendLocalParking
import Definitions.hex_43.hex_80.Def_RectangleTilingsCausalOrdinaryOwnership
import Definitions.hex_30.hex_be.Def_RectangleTilingsActualBankStockAtlas
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_cd.hex_84.Def_RectangleTilingsCausalOutsideCellReadback
import Definitions.hex_3c.hex_60.Def_RectangleTilingsCausalOutsideBankCertificate
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! One nonempty ordinary cell produces its actual positive stage, exact
stable bank certificate, and original wrapped-run ownership together. -/
set_option autoImplicit false
set_option maxHeartbeats 9200000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

open scoped Classical

structure OwnedBankCell {M mesh : ℕ+} {movie : Fin 4} {start finish : ℤ} {C : LiteralMovieChronology start finish M}
    {τ κ : Type} {phase : Site 3} {A : HalfOpenLatticeBox 3} {I : Finset τ} {J : Finset κ}
    {O : κ → HalfOpenLatticeBox 3} {side gap margin ports : ℕ} {P : Finset (Box 4)}
    (L : PreselectedTransverseLanes mesh phase A I J O side gap margin)
    (address : Fin C.count × Fin ports ↪ τ) (stock : PeriodicMovieClip M movie → Prop) (terminalWidth inset : ℕ) (physical owner : Finset (Site 4))
    {k : Fin C.count} (batch : OutsideCellBatch C movie A.finsetCells k) where
  bank : FixedBankCertificate (P := P) L address batch
  ownership : batch.channelCells ∩ physical = owner
  originalStock : ∀ p, stock (batch.original p).outgoing
  parkedArrival : ∀ p, (batch.parked p).arrival = finish
  parkedInset : ∀ p, (batch.parked p).outgoing.BankInset
    (L.box (address (k, p.castLE bank.count_le), (batch.parked p).outgoing.normal)) inset
  parkedWidth : ∀ p, terminalWidth ≤ (batch.parked p).arrivalWidth ∧ (batch.parked p).arrivalWidth < terminalWidth + (M : ℕ)

def OwnedBankCell.empty {M mesh : ℕ+} {movie : Fin 4} {start finish : ℤ} {C : LiteralMovieChronology start finish M}
    {τ κ : Type} {phase : Site 3} {A : HalfOpenLatticeBox 3} {I : Finset τ} {J : Finset κ}
    {O : κ → HalfOpenLatticeBox 3} {side gap margin ports : ℕ} {P : Finset (Box 4)}
    (L : PreselectedTransverseLanes mesh phase A I J O side gap margin)
    (address : Fin C.count × Fin ports ↪ τ) (stock : PeriodicMovieClip M movie → Prop) (terminalWidth inset : ℕ)
    (physical : Finset (Site 4)) (k : Fin C.count) :
    OwnedBankCell (P := P) L address stock terminalWidth inset physical ∅ (OutsideCellBatch.empty (movie := movie) k) :=
  ⟨FixedBankCertificate.empty L address k, by simp, fun p => Fin.elim0 p, fun p => Fin.elim0 p, fun p => Fin.elim0 p, fun p => Fin.elim0 p⟩

end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

open OutsideCellBatch
open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper leftBound rightBound : ℕ}
  {forward : Bool} {U V : Finset (Site 4)}
  (ordinary : LiteralMoviePorts M movie face upper leftBound forward U)
  (run : LiteralMoviePorts M movie face upper rightBound forward V)
  (hDis : Disjoint U V)



end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts


