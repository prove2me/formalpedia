-- Prove2me | Definitions.hex_de.hex_42.Def_RectangleTilingsArrayInventory
-- name    : RectangleTilingsArrayInventory
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:53:11.96697+00:00
-- url     : https://prove2.me/theorems/de4260c6-4956-5413-9876-b4fa6e931220
-- title:
--   RectangleTilingsArrayInventory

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
import Definitions.hex_1b.hex_38.Def_RectangleTilingsPositiveInventory
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges

/-!
# Positive sequences of original array updates

Use the tile-spaced phase row to reverse each individual height update.
A zero polynomial inventory is neutral separately at every positive
height, as seen by consecutive coefficient differences.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

variable {P : Finset (Box 4)}

def inventoryCharge (M : ℕ+) (i : Fin 4) : Multiset (Atom P) →+ Polynomial (Base M) :=
  multisetInventoryCharge (atomCharge M i)

/-- An update length is the original normal side of that same tile. -/
def upwardAtom (i : Fin 4) (a b : Atom P) : Prop := b = heightUpdate i a

abbrev ArrayPath (M : ℕ+) (i : Fin 4) :=
  PositiveInventoryPath (inventoryCharge (P := P) M i) (singletonInventoryUpdate (upwardAtom i))

def inverseRow (M : ℕ+) (i : Fin 4) (a : Atom P) (j : Fin 3) : Multiset (Atom P) :=
  ((Finset.range ((M : ℕ) / (deleteAxisBox i a.tile.val j : ℕ))).erase 0).val.map
    (rowAtom i a j)























end ContinuousRectangleTilings.ProjectedArray


