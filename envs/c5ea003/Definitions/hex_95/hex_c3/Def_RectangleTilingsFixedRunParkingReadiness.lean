-- Prove2me | Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
-- name    : RectangleTilingsFixedRunParkingReadiness
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:45:50.432659+00:00
-- url     : https://prove2.me/theorems/95c3ce89-2dbf-515d-b4b4-17b575fa07dc
-- title:
--   RectangleTilingsFixedRunParkingReadiness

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
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_c9.hex_3a.Def_RectangleTilingsStreamBridgeReadback
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! One simultaneous lane choice is reused by every chronological
batch. No previously parked lane is moved when a later batch is born. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical



structure FixedRunParking {ι κ : Type} (M : ℕ+) (movie : Fin 4)
    (ambient : HalfOpenLatticeBox 3) (I : Finset ι) (source : ι → PeriodicMovieClip M movie)
    (J : Finset κ) (obstacle : κ → HalfOpenLatticeBox 3) (gap margin : ℕ) where
  shift : ι → Site 3
  shift_periodic : ∀ p ∈ I, ∀ j, (M : ℤ) ∣ shift p j
  normal_fixed : ∀ p ∈ I, shift p (source p).normal = 0
  nested : ∀ p ∈ I, ((source p).translateFootprint (shift p)).footprint.IsNestedIn ambient
  transverse_margin : ∀ p ∈ I, ∀ j ≠ (source p).normal,
    ambient.lower j + (margin : ℤ) ≤ ((source p).translateFootprint (shift p)).footprint.lower j ∧
      ((source p).translateFootprint (shift p)).footprint.upper j + (margin : ℤ) ≤ ambient.upper j
  clears_obstacles : ∀ p ∈ I, ∀ q ∈ J,
    ((source p).translateFootprint (shift p)).footprint.SeparatedBy (obstacle q) (gap : ℤ)
  clears_sources : ∀ p ∈ I, ∀ q ∈ I,
    ((source p).translateFootprint (shift p)).footprint.SeparatedBy (source q).footprint (gap : ℤ)
  separated : (I : Set ι).Pairwise fun p q =>
    ((source p).translateFootprint (shift p)).footprint.SeparatedBy
      ((source q).translateFootprint (shift q)).footprint (gap : ℤ)



namespace FixedRunParking

variable {ι κ : Type} {M : ℕ+} {movie : Fin 4} {ambient : HalfOpenLatticeBox 3}
    {I : Finset ι} {source : ι → PeriodicMovieClip M movie} {J : Finset κ}
    {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ}

def parked (R : FixedRunParking M movie ambient I source J obstacle gap margin) (p : ι) :
    PeriodicMovieClip M movie := (source p).translateFootprint (R.shift p)



def state (R : FixedRunParking M movie ambient I source J obstacle gap margin)
    (birth : ι → ℕ) (n : ℕ) (p : ι) : PeriodicMovieClip M movie :=
  if birth p < n then R.parked p else source p











end FixedRunParking
end ContinuousRectangleTilings


