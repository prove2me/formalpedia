-- Prove2me | Definitions.hex_93.hex_f3.Def_RectangleTilingsParkedCollectorSpatialCatalogue
-- name    : RectangleTilingsParkedCollectorSpatialCatalogue
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T13:09:18.246509+00:00
-- url     : https://prove2.me/theorems/93f39ae0-b1bf-5a32-82cd-bb4e682ffd15
-- title:
--   RectangleTilingsParkedCollectorSpatialCatalogue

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
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_02.hex_d6.Def_RectangleTilingsParkedCollectorCenterFromPositions
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! The spatial part of the original collector catalogue comes from actual
parking choices. Its readback permits different movie widths and timestamps,
and preserves original sum tags when machine and outside sources are joined. -/

set_option autoImplicit false
set_option maxHeartbeats 7000000
noncomputable section
namespace ContinuousRectangleTilings
open scoped Classical

structure CollectorSpatialCatalogue {ι κ : Type} (M : ℕ+) (movie : Fin 4) (A : HalfOpenLatticeBox 3)
    (I : Finset ι) (clip : ι → PeriodicMovieClip M movie) (J : Finset κ) (obstacle : κ → HalfOpenLatticeBox 3)
    (cutoff minimum pad rawBound oldBound guard : ℕ) : Prop where
  nested : ∀ p ∈ I, (clip p).footprint.IsNestedIn A
  normal_positive : ∀ p ∈ I, (clip p).footprint.lower (clip p).normal < (clip p).footprint.upper (clip p).normal
  short_widths : ∀ p ∈ I, ∀ j ≠ (clip p).normal,
    ((max cutoff minimum : ℕ) : ℤ) ≤ (clip p).footprint.upper j - (clip p).footprint.lower j ∧
      (clip p).footprint.upper j - (clip p).footprint.lower j ≤ ((min rawBound oldBound : ℕ) : ℤ)
  short_walls : ∀ p ∈ I, ∀ j ≠ (clip p).normal,
    (guard : ℤ) ≤ (clip p).footprint.lower j - A.lower j ∧
      (guard : ℤ) ≤ A.upper j - (clip p).footprint.upper j
  normal_walls : ∀ p ∈ I,
    ((clip p).footprint.lower (clip p).normal = A.lower (clip p).normal ∨
      ((max cutoff (pad + (M : ℕ)) : ℕ) : ℤ) ≤ (clip p).footprint.lower (clip p).normal - A.lower (clip p).normal) ∧
    ((clip p).footprint.upper (clip p).normal = A.upper (clip p).normal ∨
      ((max cutoff (pad + (M : ℕ)) : ℕ) : ℤ) ≤ A.upper (clip p).normal - (clip p).footprint.upper (clip p).normal)
  far : ∀ p ∈ I,
    (guard : ℤ) ≤ (clip p).footprint.lower (clip p).normal - A.lower (clip p).normal ∨
      (guard : ℤ) ≤ A.upper (clip p).normal - (clip p).footprint.upper (clip p).normal
  pair : (I : Set ι).Pairwise fun p q => (clip p).footprint.SeparatedBy (clip q).footprint (guard : ℤ)
  physical : ∀ p ∈ I, ∀ q ∈ J, (clip p).footprint.SeparatedBy (obstacle q) (guard : ℤ)







end ContinuousRectangleTilings


