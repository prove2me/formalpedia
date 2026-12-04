-- Prove2me | solution 1 for ContinuousRectangleTilings.TerminalEscapePartition.primitive_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T04:21:41.201012+00:00
-- url     : https://prove2.me/submissions/2189d705-ff4a-4a48-971e-6133e799f235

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
import Definitions.hex_d5.hex_51.Def_RectangleTilingsTerminalEscapePartition
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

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







theorem verticalPart_disjoint (left right lower coreLower coreUpper upper : ℤ)
    (hCore : coreLower ≤ coreUpper) :
    Pairwise fun i j => Disjoint (verticalPart left right lower coreLower coreUpper upper i).finsetCells
      (verticalPart left right lower coreLower coreUpper upper j).finsetCells := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro u hui huj
  have hi := ((verticalPart left right lower coreLower coreUpper upper i).mem_finsetCells_iff u).mp hui 1
  have hj := ((verticalPart left right lower coreLower coreUpper upper j).mem_finsetCells_iff u).mp huj 1
  fin_cases i <;> fin_cases j
  all_goals first | exact hij rfl | (dsimp [verticalPart, rectangle] at hi hj; omega)



















theorem verticalPart_xbounds (left right lower coreLower coreUpper upper : ℤ) (k : Fin 3)
    (u : Site 2) (hu : u ∈ (verticalPart left right lower coreLower coreUpper upper k).finsetCells) :
    left ≤ u 0 ∧ u 0 < right := by
  have hh := ((verticalPart left right lower coreLower coreUpper upper k).mem_finsetCells_iff u).mp hu 0
  fin_cases k <;> exact hh

theorem primitive_disjoint_p2mProof_5cc4d8c4f823 (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ)
    (hT : T.lower 1 ≤ T.upper 1)
    (hX : T.upper 0 ≤ q 0 ∨ q 0 + (a : ℤ) ≤ T.lower 0) :
    Pairwise fun i j => Disjoint (primitive a T q y i).finsetCells (primitive a T q y j).finsetCells := by
  have hST (i j : Fin 3) : Disjoint (sourcePart a T y i).finsetCells (targetPart a q y j).finsetCells := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have hi := verticalPart_xbounds _ _ _ _ _ _ i u hu
    have hj := verticalPart_xbounds _ _ _ _ _ _ j u hv
    rcases hX with h | h <;> omega
  have hSC (i : Fin 3) : Disjoint (sourcePart a T y i).finsetCells (corridor a T q y).finsetCells := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have hi := verticalPart_xbounds _ _ _ _ _ _ i u hu
    have hj := (((corridor a T q y).mem_finsetCells_iff u).mp hv) 0
    by_cases hb : T.upper 0 ≤ q 0
    · simp only [corridor, if_pos hb, rectangle, Matrix.cons_val_zero] at hj
      omega
    · simp only [corridor, if_neg hb, rectangle, Matrix.cons_val_zero] at hj
      omega
  have hTC (i : Fin 3) : Disjoint (targetPart a q y i).finsetCells (corridor a T q y).finsetCells := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have hi := verticalPart_xbounds _ _ _ _ _ _ i u hu
    have hj := (((corridor a T q y).mem_finsetCells_iff u).mp hv) 0
    by_cases hb : T.upper 0 ≤ q 0
    · simp only [corridor, if_pos hb, rectangle, Matrix.cons_val_zero] at hj
      omega
    · simp only [corridor, if_neg hb, rectangle, Matrix.cons_val_zero] at hj
      omega
  intro i j hij
  cases i with
  | inl i =>
    cases j with
    | inl j => exact verticalPart_disjoint _ _ _ _ _ _ hT (by intro h; exact hij (congrArg Sum.inl h))
    | inr j =>
      cases j with
      | inl j => exact hST i j
      | inr j => exact hSC i
  | inr i =>
    cases j with
    | inl j =>
      cases i with
      | inl i => exact (hST j i).symm
      | inr i => exact (hSC j).symm
    | inr j =>
      cases i with
      | inl i =>
        cases j with
        | inl j => exact verticalPart_disjoint _ _ _ _ _ _ (by omega) (by intro h; exact hij (congrArg (fun x => Sum.inr (Sum.inl x)) h))
        | inr j => exact hTC i
      | inr i =>
        cases j with
        | inr j => exact (hij (by cases i; cases j; rfl)).elim
        | inl j => exact (hTC j).symm


















end ContinuousRectangleTilings.TerminalEscapePartition

end

theorem solution : type_of% @ContinuousRectangleTilings.TerminalEscapePartition.primitive_disjoint_p2mProof_5cc4d8c4f823 := @ContinuousRectangleTilings.TerminalEscapePartition.primitive_disjoint_p2mProof_5cc4d8c4f823
