-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_periodic_longHoleEnclosure
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T07:53:50.823313+00:00
-- url     : https://prove2.me/submissions/6b8d9985-e55b-4531-8aa5-171c8008dd8a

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
import Theorems.hex_32.hex_fa.Thm_ContinuousRectangleTilings_exists_periodic_lookaheadBox

/-! Fit a base run in a literal event band with all-period base enclosure. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings

open StationaryColumnCollar

/-- A projected wrapper preserves the two actual transverse boundary
contacts and takes its movie faces at the prescribed period cuts. -/
theorem exists_periodic_longHoleEnclosure_p2mProof_32c264aaf033
    (ambient physical : HalfOpenLatticeBox 3) (movie : Fin 3) (M : ℕ+)
    (padding margin bound : ℕ) (start finish : ℤ)
    (hPhysical : physical.IsNestedIn ambient)
    (hBound : ∀ j, physical.upper j - physical.lower j ≤ (bound : ℤ))
    (hWide : ∀ j, (bound : ℤ) < ambient.upper j - ambient.lower j)
    (hGap : ∀ j,
      (physical.lower j = ambient.lower j ∨ ((padding + (M : ℕ) + margin : ℕ) : ℤ) ≤
        physical.lower j - ambient.lower j) ∧
      (physical.upper j = ambient.upper j ∨ ((padding + (M : ℕ) + margin : ℕ) : ℤ) ≤
        ambient.upper j - physical.upper j))
    (hTimeLower : ambient.lower movie ≤ start ∧
      (start = physical.lower movie ∨ start + (padding : ℤ) ≤ physical.lower movie))
    (hTimeUpper : physical.upper movie + (padding : ℤ) ≤ finish ∧ finish ≤ ambient.upper movie) :
    ∃ E : HalfOpenLatticeBox 3,
      E.IsNestedIn ambient ∧ physical.IsNestedIn E ∧
      E.lower movie = start ∧ E.upper movie = finish ∧
      (∀ j ≠ movie, (M : ℤ) ∣ E.upper j - E.lower j) ∧
      (∀ j ≠ movie, E.upper j - E.lower j ≤ ((bound + 2 * padding + (M : ℕ) : ℕ) : ℤ)) ∧
      (∀ j, (physical.lower j = E.lower j ∨ (padding : ℤ) ≤ physical.lower j - E.lower j) ∧
        (physical.upper j = E.upper j ∨ (padding : ℤ) ≤ E.upper j - physical.upper j)) ∧
      (∀ j, (padding : ℤ) ≤ (physical.lower j - E.lower j) + (E.upper j - physical.upper j)) := by
  obtain ⟨B, hB, hNested, hPeriod, hWidth, hOuter⟩ :=
    exists_periodic_lookaheadBox ambient physical M padding margin bound hPhysical hBound hWide hGap
  let E := B.axisSlab movie start finish
  have hLow : E.lower movie = start := Function.update_self _ _ _
  have hUp : E.upper movie = finish := Function.update_self _ _ _
  have hEnds (j : Fin 3) (hj : j ≠ movie) : E.lower j = B.lower j ∧ E.upper j = B.upper j := by
    simp only [E, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, and_self]
  have hPad (j : Fin 3) :
      (physical.lower j = B.lower j ∨ (padding : ℤ) ≤ physical.lower j - B.lower j) ∧
      (physical.upper j = B.upper j ∨ (padding : ℤ) ≤ B.upper j - physical.upper j) := by
    have ht := hOuter j
    have hs := hB j
    constructor
    · rcases ht.1 with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
      · exact Or.inl (h₂.trans h₁.symm)
      · have hs' : physical.lower j - (padding : ℤ) ≥ B.lower j := by
          simpa only [ambientColumnCollar, if_neg h₁] using hs.1
        exact Or.inr (by omega)
    · rcases ht.2 with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
      · exact Or.inl (h₂.trans h₁.symm)
      · have hs' : physical.upper j + (padding : ℤ) ≤ B.upper j := by
          simpa only [ambientColumnCollar, if_neg h₁] using hs.2.2
        exact Or.inr (by omega)
  have hTime : physical.lower movie ≥ start ∧ physical.upper movie ≤ finish := by
    have h₁ := hTimeLower.2
    have h₂ := hTimeUpper.1
    omega
  have hN : physical.IsNestedIn E := by
    intro j
    rcases eq_or_ne j movie with hSelf | h
    · subst j
      simpa only [hLow, hUp] using And.intro hTime.1 (And.intro (hPhysical movie).2.1 hTime.2)
    · obtain ⟨hl, hu⟩ := hEnds j h
      obtain ⟨h₁, h₂⟩ := hPad j
      exact ⟨by omega, (hPhysical j).2.1, by omega⟩
  refine ⟨E, ?_, hN, hLow, hUp, ?_, ?_, ?_, ?_⟩
  · intro j
    rcases eq_or_ne j movie with hSelf | h
    · subst j
      rw [hLow, hUp]
      exact ⟨hTimeLower.1, hTime.1.trans ((hPhysical movie).2.1.trans hTime.2), hTimeUpper.2⟩
    · obtain ⟨hl, hu⟩ := hEnds j h
      rw [hl, hu]
      exact hNested j
  · intro j hj
    rw [(hEnds j hj).1, (hEnds j hj).2]
    exact hPeriod j
  · intro j hj
    rw [(hEnds j hj).1, (hEnds j hj).2]
    exact hWidth j
  · intro j
    rcases eq_or_ne j movie with hSelf | hj
    · subst j
      rw [hLow, hUp]
      refine ⟨hTimeLower.2.imp Eq.symm (fun h => by omega), Or.inr ?_⟩
      have h := hTimeUpper.1
      omega
    · rw [(hEnds j hj).1, (hEnds j hj).2]
      exact hPad j
  · intro j
    rcases eq_or_ne j movie with hSelf | hj
    · subst j
      rw [hLow, hUp]
      have h₁ := hTime.1
      have h₂ := hTimeUpper.1
      omega
    · obtain ⟨hl, hu⟩ := hEnds j hj
      have hC := hB j
      have hAe := hPhysical j
      have hSm := hBound j
      have hWide' := hWide j
      by_cases hL : physical.lower j = ambient.lower j
      · have hU : physical.upper j ≠ ambient.upper j := by
          intro hh
          omega
        have hu' : physical.upper j + (padding : ℤ) ≤ B.upper j := by
          simpa only [ambientColumnCollar, if_neg hU] using hC.2.2
        have hF := (hN j).1
        omega
      · have hl' : B.lower j ≤ physical.lower j - (padding : ℤ) := by
          simpa only [ambientColumnCollar, if_neg hL] using hC.1
        have hF := (hN j).2.2
        omega



end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_periodic_longHoleEnclosure_p2mProof_32c264aaf033 := @ContinuousRectangleTilings.exists_periodic_longHoleEnclosure_p2mProof_32c264aaf033
