-- Prove2me | Definitions.hex_14.hex_15.Def_RectangleTilingsArrayHeightGroups
-- name    : RectangleTilingsArrayHeightGroups
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:54:08.170562+00:00
-- url     : https://prove2.me/theorems/14152440-cd7a-5ffe-8ef0-61765028d9a7
-- title:
--   RectangleTilingsArrayHeightGroups

import Mathlib.Tactic.Abel
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Subgroup.Lattice
import Init
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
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
import Definitions.hex_de.hex_42.Def_RectangleTilingsArrayInventory
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges

/-!
# Fixed-height positive array operations

Each neutral polynomial inventory splits into neutral rows of a single
literal height. This refines the algebraic path to precisely the kinds
of neutral regions used by the geometric array movie.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}

inductive HeightGroupedArrayStep (M : ℕ+) (i : Fin 4) :
    Multiset (Atom P) → Multiset (Atom P) → Prop
  | birth (context row : Multiset (Atom P)) (k : ℕ)
      (hheight : ∀ a ∈ row, a.height = k) (hzero : inventoryCharge M i row = 0) :
      HeightGroupedArrayStep M i context (context + row)
  | death (context row : Multiset (Atom P)) (k : ℕ)
      (hheight : ∀ a ∈ row, a.height = k) (hzero : inventoryCharge M i row = 0) :
      HeightGroupedArrayStep M i (context + row) context
  | upward (context : Multiset (Atom P)) (a : Atom P) :
      HeightGroupedArrayStep M i (context + {a}) (context + {heightUpdate i a})

abbrev HeightGroupedArrayPath (M : ℕ+) (i : Fin 4) :=
  Relation.ReflTransGen (HeightGroupedArrayStep (P := P) M i)








end ContinuousRectangleTilings.ProjectedArray


