-- Prove2me | Definitions.hex_b6.hex_b1.Def_RectangleTilingsCohortTerminalMatching
-- name    : RectangleTilingsCohortTerminalMatching
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:26:32.142656+00:00
-- url     : https://prove2.me/theorems/b6b17307-42af-56fd-8e06-088f157f896a
-- title:
--   RectangleTilingsCohortTerminalMatching

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Relation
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
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Definitions.hex_b9.hex_f5.Def_RectangleTilingsOpenCornerGridPorts
import Definitions.hex_c2.hex_f4.Def_RectangleTilingsPrivateCohortComb
import Definitions.hex_3b.hex_82.Def_RectangleTilingsNetworkTree
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell

/-!
# Connecting prescribed aligned first-room sites to the private comb

Terminal order is induced by the globally distinct column labels.
The room coordinates, including both transverse offsets and the
height, are preserved exactly.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings



namespace ProtectedNetworkLayout

variable {V E : Type} {g : ℤ} (L : ProtectedNetworkLayout V E g)

/-- Reserve extra physical entrance arms in the existing terminal
rooms. These are part of the inner region and leave the protective
shell connected. The original arena boxes and normal cuts are fixed. -/
def addEntranceArms (A : V → Finset AnnularRoomIndex)
    (hA : ∀ v, A v ⊆ annularRoomArms) : ProtectedNetworkLayout V E g :=
  { L with
    arms := fun v => L.arms v ∪ A v
    arms_valid := fun v => Finset.union_subset (L.arms_valid v) (hA v)
    left_arm := fun e => Finset.mem_union_left _ (L.left_arm e)
    right_arm := fun e => Finset.mem_union_left _ (L.right_arm e) }



end ProtectedNetworkLayout

namespace PrivateCohortComb

variable {n : ℕ} (W : PrivateCohortComb n)

def terminalEntrances (axis : Fin (n + 1) → Fin 3) (side : Fin (n + 1) → Bool) :
    Room n → Finset AnnularRoomIndex
  | .inl j => {annularArmIndex (axis j) (side j)}
  | .inr _ => ∅





















end PrivateCohortComb



end ContinuousRectangleTilings


