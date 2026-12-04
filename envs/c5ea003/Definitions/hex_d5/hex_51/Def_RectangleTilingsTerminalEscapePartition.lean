-- Prove2me | Definitions.hex_d5.hex_51.Def_RectangleTilingsTerminalEscapePartition
-- name    : RectangleTilingsTerminalEscapePartition
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:15:55.746904+00:00
-- url     : https://prove2.me/theorems/d5513074-1e64-59a8-87c2-16e23dd3acd7
-- title:
--   RectangleTilingsTerminalEscapePartition

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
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
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Associated
import Definitions.hex_b1.hex_bf.Def_RectangleTilingsTerminalEscapeExterior
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours

/-!
# A private disjoint chart retaining the literal terminal room

The source and target legs are each split into their original core and
two extensions. The seventh primitive is the actual intervening bridge.
Empty extensions can subsequently be omitted. No remote endpoint plane
is propagated through the terminal room.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings.TerminalEscapePartition

open TerminalEscapes SparseDetours

def rectangle (left right lower upper : ℤ) : HalfOpenLatticeBox 2 :=
  ⟨![left, lower], ![right, upper]⟩

def verticalPart (left right lower coreLower coreUpper upper : ℤ) : Fin 3 → HalfOpenLatticeBox 2 :=
  ![rectangle left right coreLower coreUpper,
    rectangle left right lower coreLower,
    rectangle left right coreUpper upper]





def sourcePart (a : ℕ) (T : HalfOpenLatticeBox 2) (y : ℤ) : Fin 3 → HalfOpenLatticeBox 2 :=
  verticalPart (T.lower 0) (T.upper 0) (min (T.lower 1) y) (T.lower 1) (T.upper 1) (max (T.upper 1) (y + a))

def targetPart (a : ℕ) (q : Site 2) (y : ℤ) : Fin 3 → HalfOpenLatticeBox 2 :=
  verticalPart (q 0) (q 0 + a) (min (q 1) y) (q 1) (q 1 + a) (max (q 1 + a) (y + a))

def corridor (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ) : HalfOpenLatticeBox 2 :=
  if T.upper 0 ≤ q 0 then rectangle (T.upper 0) (q 0) y (y + a)
    else rectangle (q 0 + a) (T.lower 0) y (y + a)

abbrev Index := Fin 3 ⊕ (Fin 3 ⊕ Unit)

def primitive (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ) : Index → HalfOpenLatticeBox 2 :=
  Sum.elim (sourcePart a T y) (Sum.elim (targetPart a q y) (fun _ => corridor a T q y))

@[simp] theorem primitive_source (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ) :
    primitive a T q y (.inl 0) = T := by
  apply HalfOpenLatticeBox.ext <;> funext j <;> fin_cases j <;> rfl

@[simp] theorem primitive_target (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ) :
    primitive a T q y (.inr (.inl 0)) = square a q := by
  apply HalfOpenLatticeBox.ext <;> funext j <;> fin_cases j <;> rfl
















def live (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ) : Finset Index := by
  classical
  exact Finset.univ.filter (fun i => ∀ j, (primitive a T q y i).lower j < (primitive a T q y i).upper j)

@[simp] theorem mem_live (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ) (i : Index) :
    i ∈ live a T q y ↔ ∀ j, (primitive a T q y i).lower j < (primitive a T q y i).upper j := by
  classical
  simp [live]







end ContinuousRectangleTilings.TerminalEscapePartition


