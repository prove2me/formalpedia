-- Prove2me | Definitions.hex_e3.hex_bc.Def_RectangleTilingsBilateralMachineCollectorBridges
-- name    : RectangleTilingsBilateralMachineCollectorBridges
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T13:13:33.126513+00:00
-- url     : https://prove2.me/theorems/e3bc515c-e42b-511d-88fd-58a00e0edc66
-- title:
--   RectangleTilingsBilateralMachineCollectorBridges

import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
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
import Definitions.hex_a8.hex_db.Def_RectangleTilingsBackwardUnaryParkingCharge
import Definitions.hex_93.hex_f3.Def_RectangleTilingsParkedCollectorSpatialCatalogue
import Definitions.hex_84.hex_a1.Def_RectangleTilingsActualConstructedCollectorPhase
import Definitions.hex_b4.hex_2d.Def_RectangleTilingsUnaryParkingTemporalBounds
import Definitions.hex_04.hex_ad.Def_RectangleTilingsForwardUnaryParkingCharge
import Definitions.hex_52.hex_2d.Def_RectangleTilingsGuardedMachineParkedFaces
import Definitions.hex_c1.hex_90.Def_RectangleTilingsMachineEmitterUnaryGeometry
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_f3.hex_5d.Def_RectangleTilingsOrientedParkedArrivals
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Extend the actual bilateral machine's parked connectors to the
selected collector cells. Keep every literal original source and every
already compiled unary collar on its original clock. -/

set_option autoImplicit false
set_option maxHeartbeats 11000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray
open StraightMovieBridge
open scoped Classical

structure MachineCollectorFace {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {face left right : ℤ} {upper bound minWidth : ℕ} {forward : Bool} {U : Finset (Site 4)}
    (S : LiteralMoviePorts M movie face upper bound forward U)
    (C : LiteralMovieChronology left right M) (parked : Fin S.count → PeriodicMovieClip M movie) where
  original : Fin S.count → StraightMovieBridge M movie
  bridge : Fin S.count → StraightMovieBridge M movie
  sourceCells : ∀ p, (orientedSource forward (original p)).movieCells = (S.box p).finsetCells
  originalAway : ∀ p u, u ∈ (original p).cells → if forward then u movie < left else right ≤ u movie
  phase : ∀ p, (orientedCollector forward (bridge p)).phaseGroup = (S.orientedParkingClip p).phaseGroup
  footprint : ∀ p, (orientedCollector forward (bridge p)).footprint = (parked p).footprint
  normal : ∀ p, (orientedCollector forward (bridge p)).normal = (parked p).normal
  terminalTime : ∀ p, if forward then
    (bridge p).cut ≤ left ∧ (bridge p).arrival = (C.cell (actualCollectorReceive bridge p)).lower ∧
      (bridge p).arrivalWidth ≤ (C.cell (actualCollectorReceive bridge p)).width
    else right ≤ (bridge p).arrival ∧ (bridge p).cut = (C.cell (actualCollectorEmit bridge p)).upper ∧
      (bridge p).outgoing.width ≤ (C.cell (actualCollectorEmit bridge p)).width
  width : ∀ p, minWidth ≤ (orientedCollector forward (bridge p)).width ∧
    (orientedCollector forward (bridge p)).width < minWidth + (M : ℕ)
  positiveOriginal : ∀ p, FiniteRegionTiling P (original p).cells
  positiveBridge : ∀ p, FiniteRegionTiling P (bridge p).cells
  charge : ∀ p, finiteRegionCharge P (S.box p).finsetCells +
    finiteRegionCharge P (orientedCollector forward (bridge p)).movieCells = 0

 def univKey {α : Type} [Fintype α] (p : α) : ↥(Finset.univ : Finset α) := by
  classical
  exact ⟨p, Finset.mem_univ _⟩





 def emptyMachineCollectorFace {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {face left right : ℤ} {upper bound minWidth : ℕ} {forward : Bool} {U : Finset (Site 4)}
    {S : LiteralMoviePorts M movie face upper bound forward U}
    {C : LiteralMovieChronology left right M} {parked : Fin S.count → PeriodicMovieClip M movie}
    (hNone : ¬ 0 < S.count) : MachineCollectorFace (P := P) (minWidth := minWidth) S C parked := by
  have impossible (p : Fin S.count) : False := hNone (Nat.zero_lt_of_lt p.isLt)
  exact ⟨fun p => (impossible p).elim, fun p => (impossible p).elim, fun p => (impossible p).elim,
    fun p => (impossible p).elim, fun p => (impossible p).elim, fun p => (impossible p).elim,
    fun p => (impossible p).elim, fun p => (impossible p).elim, fun p => (impossible p).elim,
    fun p => (impossible p).elim, fun p => (impossible p).elim, fun p => (impossible p).elim⟩



end ContinuousRectangleTilings.ProjectedArray


