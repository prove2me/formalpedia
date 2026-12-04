-- Prove2me | Theorems.hex_ed.hex_4a.Thm_ContinuousRectangleTilings_FixedRunParking_exists_unaryParkingConnectors
-- name    : ContinuousRectangleTilings.FixedRunParking.exists_unaryParkingConnectors
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T10:03:51.978595+00:00
-- url     : https://prove2.me/theorems/ed4a9ab1-282e-50dd-992a-196495f5463b
-- title:
--   Positive connectors for a unary run-parking chronology
-- statement:
--   For a four-dimensional palette satisfying the two-axis condition and a movie axis, there is a positive transverse minimum for constructing unary parking connectors. At a common tile period, the specified fixed parking and chronology admit the connectors whenever starting endpoints and arrival have the required phases, the chronology cells have sufficient width, and the source transverse widths meet that minimum.
-- source:
--   Lean project Theorems/RectangleTilingsUnaryParkingConnectors.lean, lines 46–120.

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
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Connect every original event port to its own unary parking slot
and then to its actual parked arrival. Each connection keeps its
original normal support and is positively tiled. -/

set_option autoImplicit false
set_option maxHeartbeats 6300000
noncomputable section

section
namespace ContinuousRectangleTilings.FixedRunParking
end ContinuousRectangleTilings.FixedRunParking
open ContinuousRectangleTilings
open ContinuousRectangleTilings.FixedRunParking

open scoped Classical

variable {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}

theorem ContinuousRectangleTilings.FixedRunParking.exists_unaryParkingConnectors (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ transverse : ℕ, 0 < transverse ∧
    ∀ (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
      {ι κ : Type} {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
      {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}
      (R : FixedRunParking M movie ambient I source J obstacle gap margin)
      (C : LiteralMovieChronology start finish M) (hCount : C.count = I.card)
      (arrival : ℤ) (minWidth : ℕ),
      (∀ p ∈ I, (source p).start + ((source p).width : ℤ) ≤ start ∧
        (source p).start + ((source p).width : ℤ) ≡ start [ZMOD (M : ℤ)]) →
      finish ≤ arrival → finish ≡ arrival [ZMOD (M : ℤ)] →
      (∀ k < C.count, 2 * (minWidth + (M : ℕ)) ≤ (C.cell k).width) →
      (∀ p ∈ I, ∀ j ≠ (source p).normal, (transverse : ℤ) ≤ (source p).footprint.upper j - (source p).footprint.lower j) →
      Nonempty (UnaryParkingConnectors (P := P) R C hCount arrival minWidth) := by sorry
