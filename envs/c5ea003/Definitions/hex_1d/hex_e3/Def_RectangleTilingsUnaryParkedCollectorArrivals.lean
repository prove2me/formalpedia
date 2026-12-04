-- Prove2me | Definitions.hex_1d.hex_e3.Def_RectangleTilingsUnaryParkedCollectorArrivals
-- name    : RectangleTilingsUnaryParkedCollectorArrivals
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:00:29.305212+00:00
-- url     : https://prove2.me/theorems/1de3b9de-fa47-5147-88ff-148be545ad08
-- title:
--   RectangleTilingsUnaryParkedCollectorArrivals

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
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_54.hex_e8.Def_RectangleTilingsUnaryParkingChargeLedger
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_65.hex_1c.Def_RectangleTilingsBoundaryRecoderBridgePads
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Parked sources may wait for their own exact collector slot. The
extension keeps the prior parking reserve and original source charge. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

namespace StraightMovieBridge

variable {M : ℕ+} {movie : Fin 4}

def withLaterArrival (X : StraightMovieBridge M movie) (arrival : ℤ)
    (hLater : X.arrival ≤ arrival) (hPhase : X.arrival ≡ arrival [ZMOD (M : ℤ)]) :
    StraightMovieBridge M movie :=
  { X with
    arrival := arrival
    ordered := X.ordered.trans hLater
    phase := X.phase.trans hPhase }

theorem withLaterArrival_before (X : StraightMovieBridge M movie) (arrival cut : ℤ)
    (hLater : X.arrival ≤ arrival) (hPhase : X.arrival ≡ arrival [ZMOD (M : ℤ)])
    (hCut : cut ≤ X.arrival) :
    (X.withLaterArrival arrival hLater hPhase).cells.filter (fun u => u movie < cut) =
      X.cells.filter (fun u => u movie < cut) := by
  ext u
  rw [Finset.mem_filter, Finset.mem_filter, mem_cells_iff_interval, mem_cells_iff_interval]
  change ((X.outgoing.start ≤ u movie ∧ u movie < arrival + X.arrivalWidth ∧ _) ∧ u movie < cut) ↔
    ((X.outgoing.start ≤ u movie ∧ u movie < X.arrival + X.arrivalWidth ∧ _) ∧ u movie < cut)
  have hWidth : (0 : ℤ) ≤ X.arrivalWidth := Int.natCast_nonneg _
  constructor
  · rintro ⟨⟨hStart, _, hBase⟩, hTime⟩
    exact ⟨⟨hStart, by omega, hBase⟩, hTime⟩
  · rintro ⟨⟨hStart, _, hBase⟩, hTime⟩
    exact ⟨⟨hStart, by omega, hBase⟩, hTime⟩

end StraightMovieBridge

namespace FixedRunParking.UnaryParkingConnectors

open StraightMovieBridge

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}



variable {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}
  (D : UnaryParkingConnectors (P := P) R C hCount finish minWidth)




end FixedRunParking.UnaryParkingConnectors
end ContinuousRectangleTilings


