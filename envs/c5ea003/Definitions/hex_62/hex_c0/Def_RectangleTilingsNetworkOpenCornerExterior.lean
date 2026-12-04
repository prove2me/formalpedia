-- Prove2me | Definitions.hex_62.hex_c0.Def_RectangleTilingsNetworkOpenCornerExterior
-- name    : RectangleTilingsNetworkOpenCornerExterior
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:26:02.175495+00:00
-- url     : https://prove2.me/theorems/62c083fc-cfb3-5a1c-8fbd-b9f14b1fa1ea
-- title:
--   RectangleTilingsNetworkOpenCornerExterior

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# The exterior at an open-corner physical node

The union of its actual F and G arenas is downward closed in the
oriented positive orthant. Every exterior point can move to the common
far corner within the upward orthant starting at that point.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings



def OpenCornerDownSet (anchor : Site 3) (reverse : Fin 3 → Bool) (obstacle : Set (Site 3)) : Prop :=
  ∀ ⦃p q⦄, p ∈ obstacle → (∀ j, 0 ≤ openCornerCoordinate anchor reverse q j) →
    (∀ j, openCornerCoordinate anchor reverse q j ≤ openCornerCoordinate anchor reverse p j) →
    q ∈ obstacle



def openCornerNode (anchor : Site 3) (reverse : Fin 3 → Bool) (f L : Fin 3 → ℕ) : Set (Site 3) :=
  let A := openCornerArenas anchor reverse f L
  (A.fArena.finsetCells ∪ A.gArena : Finset (Site 3))







end ContinuousRectangleTilings


