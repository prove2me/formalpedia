-- Prove2me | Definitions.hex_41.hex_0d.Def_RectangleTilingsProtectedCohortExterior
-- name    : RectangleTilingsProtectedCohortExterior
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:27:51.63949+00:00
-- url     : https://prove2.me/theorems/410d77cd-4c63-50e3-8a68-684c6e27009e
-- title:
--   RectangleTilingsProtectedCohortExterior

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
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Definitions.hex_6a.hex_04.Def_RectangleTilingsCohortCoreCover
import Definitions.hex_ac.hex_2c.Def_RectangleTilingsCohortEscapeGuards
import Definitions.hex_3b.hex_82.Def_RectangleTilingsNetworkTree
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-!
# Actual mixed F/G exterior in one protected cohort arena

A terminal keeps its original footprint and arm. Its outer link has
the literal cut, and both its ring contacts are part of the data.
The chart covers exactly the regular shell plus the two exterior
annuli of each supplied physical terminal.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

structure CohortTerminalBranch {V E : Type} {g : ℤ} (L : ProtectedNetworkLayout V E g) where
  input : Finset (Site 3)
  arm : HalfOpenLatticeBox 3
  window : HalfOpenLatticeBox 3
  outerLink : HalfOpenLatticeBox 3
  linkCore : HalfOpenLatticeBox 3
  axis : Fin 3
  side : Bool
  room : V
  inputDisjointArm : Disjoint input arm.finsetCells
  armShell : StraightCorridorShell arm window axis g
  linkShell : StraightCorridorShell outerLink linkCore axis g
  armAttach : ∀ c : ↥(annularGridChoices outerLink linkCore), c.val ∈ annularGridChoices arm window ∧
    FatRectangularFaceAdjacent g (annularGridCell arm window c.val) (annularGridCell outerLink linkCore c.val)
  windowAttach : FatRectangularFaceAdjacent g window linkCore
  roomAttach : CorridorRoomProfile outerLink linkCore (L.room room) (L.roomCore room) axis side
  entrance : annularArmIndex axis side ∈ L.arms room

namespace CohortTerminalBranch

variable {V E : Type} {g : ℤ} {L : ProtectedNetworkLayout V E g} (T : CohortTerminalBranch L)

def outerNode : Finset (Site 3) := T.input ∪ T.arm.finsetCells



end CohortTerminalBranch

section Finite

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] {g : ℤ}
  (L : ProtectedNetworkLayout V E g) (branch : I → CohortTerminalBranch L)

abbrev CohortExteriorPiece (I : Type) := Option (I ⊕ I)

def cohortExteriorOuter : CohortExteriorPiece I → Finset (Site 3)
  | none => L.arena
  | some (.inl t) => (branch t).outerNode
  | some (.inr t) => (branch t).outerLink.finsetCells



structure ProtectedCohortExterior where
  outerDisjoint : Pairwise (fun t s => Disjoint
    (cohortExteriorOuter L branch t) (cohortExteriorOuter L branch s))

namespace ProtectedCohortExterior

variable {L branch}
variable (X : ProtectedCohortExterior L branch)

def Choice (_X : ProtectedCohortExterior L branch) : CohortExteriorPiece I → Type
  | none => L.ShellSlot
  | some (.inl t) => ↥(annularGridChoices (branch t).arm (branch t).window)
  | some (.inr t) => ↥(annularGridChoices (branch t).outerLink (branch t).linkCore)

instance (p : CohortExteriorPiece I) : Fintype (X.Choice p) := by
  rcases p with _ | ⟨t | t⟩ <;> dsimp [Choice] <;> infer_instance













































end ProtectedCohortExterior

end Finite

end ContinuousRectangleTilings


