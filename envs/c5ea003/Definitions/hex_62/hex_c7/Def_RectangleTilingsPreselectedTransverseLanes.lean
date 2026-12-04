-- Prove2me | Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
-- name    : RectangleTilingsPreselectedTransverseLanes
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:46:47.196871+00:00
-- url     : https://prove2.me/theorems/62c71c29-b6db-587e-b507-c723720f4821
-- title:
--   RectangleTilingsPreselectedTransverseLanes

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
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_91.hex_80.Def_RectangleTilingsTransverseStreamParking
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Select every possible source lane before source clips or normal spans exist. -/

set_option autoImplicit false
set_option maxHeartbeats 5500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

/-- One full-normal envelope for each source key and each possible normal.
The extra period in its two short widths permits every later residue. -/
structure PreselectedTransverseLanes {ι κ : Type} (mesh : ℕ+) (phase : Site 3)
    (ambient : HalfOpenLatticeBox 3) (I : Finset ι) (J : Finset κ)
    (obstacle : κ → HalfOpenLatticeBox 3) (side gap margin : ℕ) where
  box : ι × Fin 3 → HalfOpenLatticeBox 3
  nested : ∀ p, p.1 ∈ I → (box p).IsNestedIn ambient
  normal_lower : ∀ p, p.1 ∈ I → (box p).lower p.2 = ambient.lower p.2
  normal_upper : ∀ p, p.1 ∈ I → (box p).upper p.2 = ambient.upper p.2
  transverse_width : ∀ p, p.1 ∈ I → ∀ j ≠ p.2,
    (box p).upper j - (box p).lower j = (side : ℤ)
  transverse_phase : ∀ p, p.1 ∈ I → ∀ j ≠ p.2,
    (box p).lower j ≡ phase j [ZMOD (mesh : ℤ)] ∧
      (box p).upper j ≡ phase j [ZMOD (mesh : ℤ)]
  transverse_margin : ∀ p, p.1 ∈ I → ∀ j ≠ p.2,
    ambient.lower j + (margin : ℤ) ≤ (box p).lower j ∧
      (box p).upper j + (margin : ℤ) ≤ ambient.upper j
  clears_obstacles : ∀ p, p.1 ∈ I → ∀ q ∈ J, (box p).SeparatedBy (obstacle q) (gap : ℤ)
  separated : ((I.product Finset.univ : Finset (ι × Fin 3)) : Set (ι × Fin 3)).Pairwise
    fun p q => (box p).SeparatedBy (box q) (gap : ℤ)



end ContinuousRectangleTilings


