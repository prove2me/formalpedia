-- Prove2me | Definitions.hex_20.hex_31.Def_RectangleTilingsUnaryParkingNestedRegistry
-- name    : RectangleTilingsUnaryParkingNestedRegistry
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:55:13.344756+00:00
-- url     : https://prove2.me/theorems/20317b71-ebac-5b07-93aa-9207881add2b
-- title:
--   RectangleTilingsUnaryParkingNestedRegistry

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
import Definitions.hex_ae.hex_cd.Def_RectangleTilingsFixedRunParkingWaitingData
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Restrict an actual parking plan to native subboxes while preserving
its original source and each selected parked connector. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.FixedRunParking

/-- Read a new registry with a proof that the same parked destinations clear it. -/
def withRegistry {ι κ τ : Type} {M : ℕ+} {movie : Fin 4} {ambient : HalfOpenLatticeBox 3}
    {I : Finset ι} {source : ι → PeriodicMovieClip M movie} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
    {gap margin : ℕ} (F : FixedRunParking M movie ambient I source J obstacle gap margin)
    (nativeKeys : Finset τ) (native : τ → HalfOpenLatticeBox 3)
    (hClear : ∀ p ∈ I, ∀ q ∈ nativeKeys, (F.parked p).footprint.SeparatedBy (native q) (gap : ℤ)) :
    FixedRunParking M movie ambient I source nativeKeys native gap margin :=
  { F with clears_obstacles := hClear }

/-- Use the same stable shifts with the exact current native registry.
The old registry still guarantees clearance at the parked destinations. -/
def withNestedRegistry {ι κ τ : Type} {M : ℕ+} {movie : Fin 4} {ambient : HalfOpenLatticeBox 3}
    {I : Finset ι} {source : ι → PeriodicMovieClip M movie} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
    {gap margin : ℕ} (F : FixedRunParking M movie ambient I source J obstacle gap margin)
    (nativeKeys : Finset τ) (native : τ → HalfOpenLatticeBox 3)
    (hCovered : ∀ p ∈ nativeKeys, ∃ q ∈ J, (native p).IsNestedIn (obstacle q)) :
    FixedRunParking M movie ambient I source nativeKeys native gap margin :=
  F.withRegistry nativeKeys native (F.clears_nested_obstacle gap le_rfl nativeKeys native hCovered)

def UnaryParkingConnectors.withRegistry
    {ι κ τ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {ambient : HalfOpenLatticeBox 3}
    {I : Finset ι} {source : ι → PeriodicMovieClip M movie} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
    {gap margin : ℕ} {F : FixedRunParking M movie ambient I source J obstacle gap margin}
    {start finish arrival : ℤ} {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card}
    {minWidth : ℕ} (D : F.UnaryParkingConnectors (P := P) C hCount arrival minWidth)
    (nativeKeys : Finset τ) (native : τ → HalfOpenLatticeBox 3)
    (hClear : ∀ p ∈ I, ∀ q ∈ nativeKeys, (F.parked p).footprint.SeparatedBy (native q) (gap : ℤ)) :
    (F.withRegistry nativeKeys native hClear).UnaryParkingConnectors (P := P) C hCount arrival minWidth :=
  ⟨D.before, D.after, D.finalWidth, D.widths, D.slotWidth, D.pairPeriod, D.X, D.Y, D.sourceExact,
    D.arrivalExact, D.departingExact, D.parkedExact, D.afterCut, D.beforeCut, D.finalCut, D.Xpositive, D.Ypositive⟩

/-- Every existing connector keeps its individual original source, occupied
fine address and time face when the active native registry is read back. -/
def UnaryParkingConnectors.withNestedRegistry
    {ι κ τ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {ambient : HalfOpenLatticeBox 3}
    {I : Finset ι} {source : ι → PeriodicMovieClip M movie} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
    {gap margin : ℕ} {F : FixedRunParking M movie ambient I source J obstacle gap margin}
    {start finish arrival : ℤ} {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card}
    {minWidth : ℕ} (D : F.UnaryParkingConnectors (P := P) C hCount arrival minWidth)
    (nativeKeys : Finset τ) (native : τ → HalfOpenLatticeBox 3)
    (hCovered : ∀ p ∈ nativeKeys, ∃ q ∈ J, (native p).IsNestedIn (obstacle q)) :
    (F.withNestedRegistry nativeKeys native hCovered).UnaryParkingConnectors (P := P) C hCount arrival minWidth :=
  D.withRegistry nativeKeys native (F.clears_nested_obstacle gap le_rfl nativeKeys native hCovered)

end ContinuousRectangleTilings.FixedRunParking


