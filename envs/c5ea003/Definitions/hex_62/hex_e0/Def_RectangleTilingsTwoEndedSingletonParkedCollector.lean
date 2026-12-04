-- Prove2me | Definitions.hex_62.hex_e0.Def_RectangleTilingsTwoEndedSingletonParkedCollector
-- name    : RectangleTilingsTwoEndedSingletonParkedCollector
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:03:06.075616+00:00
-- url     : https://prove2.me/theorems/62e019cd-9877-5926-a9a9-55054b9a113f
-- title:
--   RectangleTilingsTwoEndedSingletonParkedCollector

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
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
import Mathlib.Data.Finset.Max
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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Definitions.hex_2b.hex_19.Def_RectangleTilingsSelectedLiteralPhaseWindow
import Definitions.hex_a8.hex_db.Def_RectangleTilingsBackwardUnaryParkingCharge
import Definitions.hex_5b.hex_b3.Def_RectangleTilingsSingletonParkedPhaseSolver
import Definitions.hex_c7.hex_3c.Def_RectangleTilingsPhaseCapWrapperCharge
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The two-ended parked collector is solved using its actual singleton
terminal geometry. The source charge ledger is retained through both
orientations. Numerical solvers are selected here; there is no supplied
positive target-phase filler. The sole remaining filling input for each
geometric plan is its literal projected native cap-and-middle complement.
-/

set_option autoImplicit false
set_option maxHeartbeats 11000000
noncomputable section

namespace ContinuousRectangleTilings
open scoped BigOperators Classical
open StraightMovieBridge

structure SingletonParkedCollectorPhase {τ : Type} (P : Finset (Box 4)) (M : ℕ+)
    (movie : Fin 4) (A : HalfOpenLatticeBox 3) (physical raw : Finset (Site 3))
    (S : Finset τ) (clip : τ → PeriodicMovieClip M movie) (upper : τ → Bool)
    (time : ℤ) (height : ℕ) (r : CollectorPhaseGroup M)
    (minimum nativeCount carrierCount oldBound oldClear C mesh : ℕ) where
  nativeKey : Type
  foreignKey : Type
  pad : ℕ
  window : SelectedLiteralPhaseWindow A r pad
  I : Finset nativeKey
  W : nativeKey → HalfOpenLatticeBox 3
  J : Finset foreignKey
  E : foreignKey → HalfOpenLatticeBox 3
  geometry : SingletonParkedPhasePlan P M movie r.1 A time height window.start window.n
    I W J E physical raw S clip upper minimum nativeCount carrierCount oldBound oldClear C mesh

namespace SingletonParkedCollectorPhase

variable {τ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3}
  {physical raw : Finset (Site 3)} {S : Finset τ} {clip : τ → PeriodicMovieClip M movie} {upper : τ → Bool}
  {time : ℤ} {height : ℕ} {r : CollectorPhaseGroup M}
  {minimum nativeCount carrierCount oldBound oldClear C mesh : ℕ}
  (D : SingletonParkedCollectorPhase P M movie A physical raw S clip upper time height r
    minimum nativeCount carrierCount oldBound oldClear C mesh)

def nativeComplement : Finset (Site 3) :=
  (((phaseCapCells A r.1 D.window.start D.window.finish ∪ D.I.biUnion (fun p => (D.W p).finsetCells)) \
    physical) \ D.J.biUnion (fun p => (D.E p).finsetCells))



end SingletonParkedCollectorPhase

namespace StraightMovieBridge





end StraightMovieBridge



end ContinuousRectangleTilings


