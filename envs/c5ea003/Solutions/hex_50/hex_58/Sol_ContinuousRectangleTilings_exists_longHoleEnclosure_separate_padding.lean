-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_longHoleEnclosure_separate_padding
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T08:10:09.045829+00:00
-- url     : https://prove2.me/submissions/1ee3833c-d44a-4ae4-a7d6-c4715895652f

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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_5b.hex_05.Def_RectangleTilingsFaceFragmentBoxes
import Definitions.hex_32.hex_ec.Def_RectangleTilingsExactRegionStretch
import Definitions.hex_4d.hex_a5.Def_RectangleTilingsSingleHoleContraction
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_38.hex_2f.Def_RectangleTilingsRoutedPhysicalFiller
import Definitions.hex_ef.hex_13.Def_RectangleTilingsBoundedPhysicalHoleFiller
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_7d.hex_5f.Def_RectangleTilingsColumnCollarPlacement
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Theorems.hex_e5.hex_6d.Thm_ContinuousRectangleTilings_exists_periodic_longHoleEnclosure

/-! Fit a base run in a literal event band with all-period base enclosure. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings

open StationaryColumnCollar



/-- The horizontal isolation can be enlarged after the physical
movie margins have been fixed. The literal movie cuts remain unchanged. -/
theorem exists_longHoleEnclosure_separate_padding_p2mProof_a8e55889c3e4
    (ambient physical : HalfOpenLatticeBox 3) (movie : Fin 3) (M : ℕ+)
    (basePadding moviePadding margin bound : ℕ) (start finish : ℤ)
    (hPhysical : physical.IsNestedIn ambient)
    (hBound : ∀ j, physical.upper j - physical.lower j ≤ (bound : ℤ))
    (hWide : ∀ j ≠ movie, (bound : ℤ) < ambient.upper j - ambient.lower j)
    (hGap : ∀ j ≠ movie,
      (physical.lower j = ambient.lower j ∨ ((basePadding + (M : ℕ) + margin : ℕ) : ℤ) ≤
        physical.lower j - ambient.lower j) ∧
      (physical.upper j = ambient.upper j ∨ ((basePadding + (M : ℕ) + margin : ℕ) : ℤ) ≤
        ambient.upper j - physical.upper j))
    (hLower : ambient.lower movie ≤ start ∧
      (start = physical.lower movie ∨ start + (moviePadding : ℤ) ≤ physical.lower movie))
    (hUpper : physical.upper movie + (moviePadding : ℤ) ≤ finish ∧ finish ≤ ambient.upper movie) :
    ∃ E : HalfOpenLatticeBox 3,
      let pad j := if j = movie then moviePadding else basePadding
      E.IsNestedIn ambient ∧ physical.IsNestedIn E ∧
      E.lower movie = start ∧ E.upper movie = finish ∧
      (∀ j ≠ movie, (M : ℤ) ∣ E.upper j - E.lower j) ∧
      (∀ j ≠ movie, E.upper j - E.lower j ≤ ((bound + 2 * basePadding + (M : ℕ) : ℕ) : ℤ)) ∧
      (∀ j, (physical.lower j = E.lower j ∨ (pad j : ℤ) ≤ physical.lower j - E.lower j) ∧
        (physical.upper j = E.upper j ∨ (pad j : ℤ) ≤ E.upper j - physical.upper j)) ∧
      (∀ j, (pad j : ℤ) ≤ (physical.lower j - E.lower j) + (E.upper j - physical.upper j)) := by
  let reach : ℤ := (basePadding : ℤ) + (M : ℤ) + (margin : ℤ) + (bound : ℤ) + 1
  let A := ambient.axisSlab movie (physical.lower movie - reach) (physical.upper movie + reach)
  have hAlo : A.lower movie = physical.lower movie - reach := Function.update_self _ _ _
  have hAhi : A.upper movie = physical.upper movie + reach := Function.update_self _ _ _
  have hAFar (j : Fin 3) (hj : j ≠ movie) : A.lower j = ambient.lower j ∧ A.upper j = ambient.upper j := by
    simp only [A, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, and_self]
  have hReach : (basePadding : ℤ) + (M : ℤ) + (margin : ℤ) ≤ reach := by dsimp only [reach]; omega
  have hReach' : (bound : ℤ) < reach := by dsimp only [reach]; omega
  have hPhy : physical.IsNestedIn A := by
    intro j
    rcases eq_or_ne j movie with hSelf | hj
    · subst j
      rw [hAlo, hAhi]
      exact ⟨by omega, (hPhysical movie).2.1, by omega⟩
    · rw [(hAFar j hj).1, (hAFar j hj).2]
      exact hPhysical j
  have hBig (j : Fin 3) : (bound : ℤ) < A.upper j - A.lower j := by
    rcases eq_or_ne j movie with hSelf | hj
    · subst j
      rw [hAlo, hAhi]
      have h := (hPhysical movie).2.1
      omega
    · rw [(hAFar j hj).1, (hAFar j hj).2]
      exact hWide j hj
  have hMargin (j : Fin 3) :
      (physical.lower j = A.lower j ∨ ((basePadding + (M : ℕ) + margin : ℕ) : ℤ) ≤
        physical.lower j - A.lower j) ∧
      (physical.upper j = A.upper j ∨ ((basePadding + (M : ℕ) + margin : ℕ) : ℤ) ≤
        A.upper j - physical.upper j) := by
    rcases eq_or_ne j movie with hSelf | hj
    · subst j
      rw [hAlo, hAhi]
      push_cast
      exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
    · rw [(hAFar j hj).1, (hAFar j hj).2]
      exact hGap j hj
  obtain ⟨E₀, hE₀, hP₀, _, _, hPer, hWidth, hBuffer, hRoom⟩ :=
    exists_periodic_longHoleEnclosure A physical movie M basePadding margin bound
      (physical.lower movie) (physical.upper movie + (basePadding : ℤ)) hPhy hBound hBig hMargin
      ⟨(hPhy movie).1, Or.inl rfl⟩ ⟨le_rfl, by rw [hAhi]; omega⟩
  let E := E₀.axisSlab movie start finish
  have hLo : E.lower movie = start := Function.update_self _ _ _
  have hHi : E.upper movie = finish := Function.update_self _ _ _
  have hSame (j : Fin 3) (hj : j ≠ movie) : E.lower j = E₀.lower j ∧ E.upper j = E₀.upper j := by
    simp only [E, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, and_self]
  have hl : start ≤ physical.lower movie := by have h := hLower.2; omega
  have hu : physical.upper movie ≤ finish := by have h := hUpper.1; omega
  refine ⟨E, ?_, ?_, hLo, hHi, ?_, ?_, ?_, ?_⟩
  · intro j
    rcases eq_or_ne j movie with hSelf | hj
    · subst j
      rw [hLo, hHi]
      exact ⟨hLower.1, hl.trans ((hPhysical movie).2.1.trans hu), hUpper.2⟩
    · rw [(hSame j hj).1, (hSame j hj).2, ← (hAFar j hj).1, ← (hAFar j hj).2]
      exact hE₀ j
  · intro j
    rcases eq_or_ne j movie with hSelf | hj
    · subst j
      rw [hLo, hHi]
      exact ⟨hl, (hPhysical movie).2.1, hu⟩
    · rw [(hSame j hj).1, (hSame j hj).2]
      exact hP₀ j
  · intro j hj
    rw [(hSame j hj).1, (hSame j hj).2]
    exact hPer j hj
  · intro j hj
    rw [(hSame j hj).1, (hSame j hj).2]
    exact hWidth j hj
  · intro j
    rcases eq_or_ne j movie with hSelf | hj
    · subst j
      simp only [hLo, hHi, if_pos rfl, if_true]
      exact ⟨hLower.2.imp Eq.symm (fun h => by omega), Or.inr (by have h := hUpper.1; omega)⟩
    · dsimp only
      rw [(hSame j hj).1, (hSame j hj).2, if_neg hj]
      exact hBuffer j
  · intro j
    rcases eq_or_ne j movie with hSelf | hj
    · subst j
      simp only [hLo, hHi, if_pos rfl, if_true]
      have h := hUpper.1
      omega
    · dsimp only
      rw [(hSame j hj).1, (hSame j hj).2, if_neg hj]
      exact hRoom j

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_longHoleEnclosure_separate_padding_p2mProof_a8e55889c3e4 := @ContinuousRectangleTilings.exists_longHoleEnclosure_separate_padding_p2mProof_a8e55889c3e4
