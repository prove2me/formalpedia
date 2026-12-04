-- Prove2me | Theorems.hex_c4.hex_15.Thm_ContinuousRectangleTilings_FixedRunParking_UnaryParkingConnectors_exists_uniform_chargedBackwardArrivals_at_literalCollectorPhaseSlots
-- name    : ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors.exists_uniform_chargedBackwardArrivals_at_literalCollectorPhaseSlots
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T11:50:14.373632+00:00
-- url     : https://prove2.me/theorems/c415303a-999b-5152-9f19-c466f55d5078
-- title:
--   Backward arrivals at literal collector phase slots
-- statement:
--   For each parked channel in a backward family, choose a reflected arrival with the literal collector cell of its phase. The outgoing clip has the original phase and normal dimensions and the parked footprint. Its arrival is positively tiled, balances the reflected source charge and satisfies the exact late slice identity.
-- source:
--   Lean project Theorems/RectangleTilingsBackwardUnaryParkingCharge.lean, lines 43–125. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192).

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
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Backward arrivals retain their reflected original source charges,
their fixed actual widths, and the entire already constructed parking
reserve on the upper side of the collector. -/

set_option autoImplicit false
set_option maxHeartbeats 6200000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open scoped Classical

namespace ContinuousRectangleTilings.StraightMovieBridge



end ContinuousRectangleTilings.StraightMovieBridge



section
namespace ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors
end ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors
open ContinuousRectangleTilings
open ContinuousRectangleTilings.FixedRunParking
open ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}

theorem ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors.exists_uniform_chargedBackwardArrivals_at_literalCollectorPhaseSlots
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ transverse : ℕ, 0 < transverse ∧
    ∀ {ι κ : Type}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}
  (D : UnaryParkingConnectors (P := P) R C hCount finish minWidth),
    ∀ {left right : ℤ} (K : LiteralMovieChronology left right M) (center : ℤ),
    K.count = 3 * (M : ℕ) → finish ≤ center - right → finish ≡ center - right [ZMOD (M : ℤ)] →
    (∀ k < K.count, minWidth + (M : ℕ) ≤ (K.cell k).width) →
    (∀ p ∈ I, ∀ j ≠ (source p).normal,
      (transverse : ℤ) ≤ (source p).footprint.upper j - (source p).footprint.lower j) →
    ∃ Y : ↥I → StraightMovieBridge M movie,
      (∀ p,
        let k := (collectorPhaseIndex M (Y p).outgoing.phaseGroup).val
        (Y p).cut = (K.cell k).upper ∧ right ≤ (Y p).arrival ∧
        (Y p).outgoing.width = D.finalWidth p ∧
        (Y p).outgoing.width ≤ (K.cell k).width ∧
        (Y p).outgoing.phaseGroup = (source p.val).phaseGroup ∧
        (Y p).outgoing.normalStart = (source p.val).normalStart ∧
        (Y p).outgoing.normalLength = (source p.val).normalLength ∧
        (Y p).outgoing.footprint = (R.parked p.val).footprint ∧
        FiniteRegionTiling P (Y p).cells ∧
        finiteRegionCharge P (reflectRegion movie center (source p.val).movieCells) +
          finiteRegionCharge P (Y p).outgoing.movieCells = 0) ∧
      ((Finset.univ.biUnion fun p => (Y p).cells).filter (fun u => center - finish ≤ u movie)) =
        (reflectRegion movie center (Finset.univ.biUnion fun p => (D.Y p).cells)).filter
          (fun u => center - finish ≤ u movie) := by sorry
