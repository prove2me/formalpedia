-- Prove2me | Definitions.hex_01.hex_53.Def_RectangleTilingsSpacedPeriodicEnclosures
-- name    : RectangleTilingsSpacedPeriodicEnclosures
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:25:09.654481+00:00
-- url     : https://prove2.me/theorems/01533904-e9e8-520d-be5b-7d8a32a946d0
-- title:
--   RectangleTilingsSpacedPeriodicEnclosures

import Mathlib.Data.Fintype.EquivFin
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
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import Definitions.hex_ab.hex_cc.Def_RectangleTilingsCohortCutGeometry
import Definitions.hex_b9.hex_f9.Def_RectangleTilingsEndpointAvoidance
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! Phase-preserving asymmetric collars with a common spaced roster of
outer endpoints. Every inner body remains literal. -/

set_option autoImplicit false
set_option maxHeartbeats 5800000
noncomputable section

namespace ContinuousRectangleTilings

structure SpacedPeriodicEnclosureRoster {ι : Type} (I : Finset ι) (B : HalfOpenLatticeBox 3)
    (X : ι → HalfOpenLatticeBox 3) (fixed : Fin 3 → Finset ℤ) (M margin spacing budget : ℕ) where
  outer : ι → HalfOpenLatticeBox 3
  levels : Fin 3 → Finset ℤ
  keep_fixed : ∀ j, fixed j ⊆ levels j
  level_count : ∀ j, (levels j).card ≤ budget
  spaced : ∀ j, ∀ x ∈ levels j, ∀ y ∈ levels j, x < y → (spacing : ℤ) ≤ y - x
  enclosed : ∀ p ∈ I, (X p).IsNestedIn (outer p) ∧ (outer p).IsNestedIn B
  endpoints : ∀ p ∈ I, UsesCuts levels (outer p)
  lower_pad : ∀ p ∈ I, ∀ j,
    ((outer p).lower j = B.lower j ∧ (X p).lower j = B.lower j) ∨
    ((margin : ℤ) ≤ (X p).lower j - (outer p).lower j ∧
      (M : ℤ) ∣ (X p).lower j - (outer p).lower j)
  upper_pad : ∀ p ∈ I, ∀ j,
    ((outer p).upper j = B.upper j ∧ (X p).upper j = B.upper j) ∨
    ((margin : ℤ) ≤ (outer p).upper j - (X p).upper j ∧
      (M : ℤ) ∣ (outer p).upper j - (X p).upper j)
  growth : ∀ p ∈ I, ∀ j,
    let reach := margin + endpointAvoidanceWidth budget M spacing
    (X p).lower j - (outer p).lower j ≤ (reach : ℤ) ∧
      (outer p).upper j - (X p).upper j ≤ (reach : ℤ)




namespace SpacedPeriodicEnclosureRoster

variable {ι : Type} {I : Finset ι} {B : HalfOpenLatticeBox 3} {X : ι → HalfOpenLatticeBox 3}
  {fixed : Fin 3 → Finset ℤ} {M margin spacing budget : ℕ}
  (R : SpacedPeriodicEnclosureRoster I B X fixed M margin spacing budget)





end SpacedPeriodicEnclosureRoster

end ContinuousRectangleTilings


