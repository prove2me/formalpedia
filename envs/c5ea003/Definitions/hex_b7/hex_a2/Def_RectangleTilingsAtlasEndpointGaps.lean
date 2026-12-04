-- Prove2me | Definitions.hex_b7.hex_a2.Def_RectangleTilingsAtlasEndpointGaps
-- name    : RectangleTilingsAtlasEndpointGaps
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:49:00.174487+00:00
-- url     : https://prove2.me/theorems/b7a2b5b4-4aa5-56a2-a0a6-515f3f704534
-- title:
--   RectangleTilingsAtlasEndpointGaps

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
import Mathlib.Algebra.MonoidAlgebra.Lift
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
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_0b.hex_b3.Def_RectangleTilingsWallPhaseAtlas
import Definitions.hex_21.hex_fb.Def_RectangleTilingsPeriodicRodExterior
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! The exterior chart requires separation of actual endpoints. -/
set_option autoImplicit false

namespace ContinuousRectangleTilings.ProjectedRodExterior

def EndpointGaps {ι : Type} (I : Finset ι) (B : HalfOpenLatticeBox 3)
    (box : ι → HalfOpenLatticeBox 3) (fat : ℕ) : Prop :=
  ∀ j x y, x ∈ endpointLevels I B box j → y ∈ endpointLevels I B box j →
    x < y → (fat : ℤ) ≤ y - x









end ContinuousRectangleTilings.ProjectedRodExterior


