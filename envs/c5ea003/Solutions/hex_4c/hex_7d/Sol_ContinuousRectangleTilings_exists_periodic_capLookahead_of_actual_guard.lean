-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_periodic_capLookahead_of_actual_guard
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T08:35:15.075492+00:00
-- url     : https://prove2.me/submissions/7b9f9e8d-73f0-42f3-ac0c-cfd328019927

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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_ba.hex_95.Def_RectangleTilingsDirectionalCapSlices
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_7d.hex_5f.Def_RectangleTilingsColumnCollarPlacement
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Theorems.hex_32.hex_fa.Thm_ContinuousRectangleTilings_exists_periodic_lookaheadBox

/-! Extending the base of a run wrapper with positive cap space keeps
its original normal endpoints available for the eventual restoration. -/

set_option autoImplicit false

noncomputable section

namespace ContinuousRectangleTilings



/-- A nested port outside the extended reserve has the requested
separation from the actual inner wrapper in the same direction. -/
theorem HalfOpenLatticeBox.SeparatedBy.protected_runCapCollar {ambient inner outer Q : HalfOpenLatticeBox 3}
    {pad : ℤ} (hQ : Q.IsNestedIn ambient) (hPos : ∀ j, Q.lower j < Q.upper j)
    (hPad : ∀ j, (outer.lower j = ambient.lower j ∨ pad ≤ inner.lower j - outer.lower j) ∧
      (outer.upper j = ambient.upper j ∨ pad ≤ outer.upper j - inner.upper j))
    (hApart : Q.SeparatedBy outer 0) : Q.SeparatedBy inner pad := by
  obtain ⟨j, hj⟩ := hApart
  refine ⟨j, ?_⟩
  have hPos' := hPos j
  have hN := hQ j
  obtain ⟨hl, hu⟩ := hPad j
  rcases hj with h | h
  · left
    rcases hl with hl | hl <;> omega
  · right
    rcases hu with hu | hu <;> omega




end ContinuousRectangleTilings

end

/-! Place the cap's temporary reserve around the whole actual neighboring workspace. -/

set_option autoImplicit false

noncomputable section

namespace ContinuousRectangleTilings

open StationaryColumnCollar

theorem exists_periodic_capLookahead_of_actual_guard_p2mProof_30bb8d48cb0d
    (A F guard : HalfOpenLatticeBox 3) (M : ℕ+) (reach pad margin bound : ℕ)
    (hF : F.IsNestedIn A) (hGuard : guard.IsNestedIn A)
    (hGrow : ∀ j, F.lower j - guard.lower j ≤ (reach : ℤ) ∧
      guard.upper j - F.upper j ≤ (reach : ℤ))
    (hWidth : ∀ j, F.upper j - F.lower j ≤ (bound : ℤ))
    (hRoom : ∀ j, (bound : ℤ) < A.upper j - A.lower j)
    (hBoundary : ∀ j,
      (F.lower j = A.lower j ∨ ((reach + pad + (M : ℕ) + margin : ℕ) : ℤ) ≤ F.lower j - A.lower j) ∧
      (F.upper j = A.upper j ∨ ((reach + pad + (M : ℕ) + margin : ℕ) : ℤ) ≤ A.upper j - F.upper j)) :
    ∃ E : HalfOpenLatticeBox 3, guard.IsNestedIn E ∧ E.IsNestedIn A ∧
      (∀ j, (M : ℤ) ∣ E.upper j - E.lower j) ∧
      (∀ j, ((reach + pad : ℕ) : ℤ) ≤ E.upper j - E.lower j ∧
        E.upper j - E.lower j ≤ ((bound + 2 * (reach + pad) + (M : ℕ) : ℕ) : ℤ)) ∧
      (∀ j, (E.lower j = A.lower j ∨ (margin : ℤ) ≤ E.lower j - A.lower j) ∧
        (E.upper j = A.upper j ∨ (margin : ℤ) ≤ A.upper j - E.upper j)) ∧
      (∀ j, F.lower j - E.lower j ≤ ((bound + 2 * (reach + pad) + (M : ℕ) : ℕ) : ℤ) ∧
        E.upper j - F.upper j ≤ ((bound + 2 * (reach + pad) + (M : ℕ) : ℕ) : ℤ)) ∧
      (∀ Q : HalfOpenLatticeBox 3, Q.IsNestedIn A → (∀ j, Q.lower j < Q.upper j) →
        Q.SeparatedBy E 0 → Q.SeparatedBy guard (pad : ℤ)) := by
  let C := ambientColumnCollar A F (reach + pad)
  obtain ⟨E, hCE, hEA, hP, hWide, hWall⟩ := exists_periodic_lookaheadBox A F M (reach + pad)
    margin bound hF hWidth hRoom hBoundary
  have hGrowGuard (j : Fin 3) :
      (E.lower j = A.lower j ∨ (pad : ℤ) ≤ guard.lower j - E.lower j) ∧
      (E.upper j = A.upper j ∨ (pad : ℤ) ≤ E.upper j - guard.upper j) := by
    have hh := hCE j
    have h := hGrow j
    constructor
    · by_cases e : F.lower j = A.lower j
      · exact Or.inl ((hWall j).1.resolve_right (fun hn => hn.1 e)).1
      · have he : C.lower j = F.lower j - ((reach + pad : ℕ) : ℤ) := by
          simp only [C, ambientColumnCollar, e, if_false]
        change E.lower j ≤ C.lower j ∧ _ at hh
        push_cast at he
        exact Or.inr (by omega)
    · by_cases e : F.upper j = A.upper j
      · exact Or.inl ((hWall j).2.resolve_right (fun hn => hn.1 e)).1
      · have he : C.upper j = F.upper j + ((reach + pad : ℕ) : ℤ) := by
          simp only [C, ambientColumnCollar, e, if_false]
        change E.lower j ≤ C.lower j ∧ C.lower j ≤ C.upper j ∧ C.upper j ≤ E.upper j at hh
        push_cast at he
        exact Or.inr (by omega)
  have hNe (j : Fin 3) : F.lower j ≠ A.lower j ∨ F.upper j ≠ A.upper j := by
    have h := hWidth j
    have hh := hRoom j
    by_contra hn
    push Not at hn
    omega
  have hCF (j : Fin 3) : C.lower j ≤ F.lower j ∧ F.upper j ≤ C.upper j := by
    have h : (0 : ℤ) ≤ ((reach + pad : ℕ) : ℤ) := by positivity
    unfold C ambientColumnCollar
    simp only
    split <;> split <;> omega
  refine ⟨E, ?_, hEA, hP, ?_, (fun j => ⟨(hWall j).1.imp And.left And.right,
    (hWall j).2.imp And.left And.right⟩), ?_, ?_⟩
  · intro j
    obtain ⟨hl, hu⟩ := hGrowGuard j
    have hg := hGuard j
    have hPos := Int.natCast_nonneg pad
    rcases hl with hl | hl <;> rcases hu with hu | hu <;> omega
  · intro j
    have hC := hCE j
    change E.lower j ≤ C.lower j ∧ C.lower j ≤ C.upper j ∧ C.upper j ≤ E.upper j at hC
    have hF := hF j
    obtain ⟨hl, hu⟩ := hCF j
    rcases hNe j with h | h
    · have e : C.lower j = F.lower j - ((reach + pad : ℕ) : ℤ) := by simp [C, ambientColumnCollar, h]
      exact ⟨by omega, hWide j⟩
    · have e : C.upper j = F.upper j + ((reach + pad : ℕ) : ℤ) := by simp [C, ambientColumnCollar, h]
      exact ⟨by omega, hWide j⟩
  · intro j
    have h := (hF j).2.1
    have hw := hWide j
    have he := hCE j
    change E.lower j ≤ C.lower j ∧ C.lower j ≤ C.upper j ∧ C.upper j ≤ E.upper j at he
    have hh := hCF j
    omega
  · intro Q hQ hPos hSep
    exact hSep.protected_runCapCollar hQ hPos hGrowGuard

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_periodic_capLookahead_of_actual_guard_p2mProof_30bb8d48cb0d := @ContinuousRectangleTilings.exists_periodic_capLookahead_of_actual_guard_p2mProof_30bb8d48cb0d
