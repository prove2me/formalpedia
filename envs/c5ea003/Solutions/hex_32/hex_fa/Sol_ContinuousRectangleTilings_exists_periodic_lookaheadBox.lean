-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_periodic_lookaheadBox
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T07:35:39.258895+00:00
-- url     : https://prove2.me/submissions/f05d3a9f-99f7-4a27-8e81-cea3c2b2dad2

import Mathlib.Data.Nat.Find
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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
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
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_7d.hex_5f.Def_RectangleTilingsColumnCollarPlacement
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! Periodic reserves around the complete bounded workspace of a neighboring event. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings

open StationaryColumnCollar

/-- Select a periodic reserve containing the full prescribed padding at
every free endpoint, retaining the exact ambient boundary contacts. -/
theorem exists_periodic_lookaheadBox_p2mProof_835959e7830d (A F : HalfOpenLatticeBox 3) (M : ℕ+) (padding margin bound : ℕ)
    (hF : F.IsNestedIn A) (hBound : ∀ j, F.upper j - F.lower j ≤ (bound : ℤ))
    (hRoom : ∀ j, (bound : ℤ) < A.upper j - A.lower j)
    (hGap : ∀ j,
      (F.lower j = A.lower j ∨ ((padding + (M : ℕ) + margin : ℕ) : ℤ) ≤ F.lower j - A.lower j) ∧
      (F.upper j = A.upper j ∨ ((padding + (M : ℕ) + margin : ℕ) : ℤ) ≤ A.upper j - F.upper j)) :
    ∃ E : HalfOpenLatticeBox 3,
      (ambientColumnCollar A F padding).IsNestedIn E ∧ E.IsNestedIn A ∧
      (∀ j, (M : ℤ) ∣ E.upper j - E.lower j) ∧
      (∀ j, E.upper j - E.lower j ≤ ((bound + 2 * padding + (M : ℕ) : ℕ) : ℤ)) ∧
      (∀ j, ((E.lower j = A.lower j ∧ F.lower j = A.lower j) ∨
          (F.lower j ≠ A.lower j ∧ (margin : ℤ) ≤ E.lower j - A.lower j)) ∧
        ((E.upper j = A.upper j ∧ F.upper j = A.upper j) ∨
          (F.upper j ≠ A.upper j ∧ (margin : ℤ) ≤ A.upper j - E.upper j))) := by
  let C := ambientColumnCollar A F padding
  let width (j : Fin 3) := C.upper j - C.lower j
  let rounding (j : Fin 3) := roundUpMultiple (M : ℕ) (width j) - width j
  let E : HalfOpenLatticeBox 3 :=
    ⟨fun j => if F.upper j = A.upper j then C.lower j - rounding j else C.lower j,
     fun j => if F.upper j = A.upper j then C.upper j else C.upper j + rounding j⟩
  have hRound (j : Fin 3) : 0 ≤ rounding j ∧ rounding j < (M : ℤ) := by
    have h := (roundUpMultiple_spec M.pos (width j)).2
    dsimp only [rounding]
    omega
  have hClo (j : Fin 3) : C.lower j = if F.lower j = A.lower j then F.lower j else F.lower j - (padding : ℤ) := rfl
  have hChi (j : Fin 3) : C.upper j = if F.upper j = A.upper j then F.upper j else F.upper j + (padding : ℤ) := rfl
  have hFree (j : Fin 3) : ¬ (F.lower j = A.lower j ∧ F.upper j = A.upper j) := by
    have h := hBound j
    have hh := hRoom j
    rintro ⟨h₁, h₂⟩
    omega
  have hWidth (j : Fin 3) : E.upper j - E.lower j = roundUpMultiple (M : ℕ) (width j) := by
    have hh : C.upper j - C.lower j = width j := rfl
    by_cases he : F.upper j = A.upper j <;>
      simp [E, he, rounding] <;> omega
  have hLower (j : Fin 3) : 0 ≤ C.lower j - E.lower j ∧ C.lower j - E.lower j ≤ rounding j := by
    have h := hRound j
    by_cases he : F.upper j = A.upper j <;> simp [E, he] <;> omega
  have hUpper (j : Fin 3) : 0 ≤ E.upper j - C.upper j ∧ E.upper j - C.upper j ≤ rounding j := by
    have h := hRound j
    by_cases he : F.upper j = A.upper j <;> simp [E, he] <;> omega
  have hBoundaries (j : Fin 3) :
      ((E.lower j = A.lower j ∧ F.lower j = A.lower j) ∨
        (F.lower j ≠ A.lower j ∧ (margin : ℤ) ≤ E.lower j - A.lower j)) ∧
      ((E.upper j = A.upper j ∧ F.upper j = A.upper j) ∨
        (F.upper j ≠ A.upper j ∧ (margin : ℤ) ≤ A.upper j - E.upper j)) := by
    obtain ⟨h₁, h₂⟩ := hGap j
    push_cast at h₁ h₂
    obtain ⟨_, hq⟩ := hRound j
    constructor
    · by_cases he : F.lower j = A.lower j
      · have hn : F.upper j ≠ A.upper j := fun hu => hFree j ⟨he, hu⟩
        exact Or.inl ⟨by simpa only [E, if_neg hn, hClo, if_pos he] using he, he⟩
      · have hfit := h₁.resolve_left he
        have hC := hClo j
        rw [if_neg he] at hC
        have h := (hLower j).2
        exact Or.inr ⟨he, by omega⟩
    · by_cases he : F.upper j = A.upper j
      · exact Or.inl ⟨by simpa only [E, if_pos he, hChi] using he, he⟩
      · have hfit := h₂.resolve_left he
        have hC := hChi j
        rw [if_neg he] at hC
        have h := (hUpper j).2
        exact Or.inr ⟨he, by omega⟩
  have hCLow (j : Fin 3) : C.lower j ≤ F.lower j ∧ F.lower j - C.lower j ≤ (padding : ℤ) := by
    rw [hClo]
    split <;> omega
  have hCHigh (j : Fin 3) : F.upper j ≤ C.upper j ∧ C.upper j - F.upper j ≤ (padding : ℤ) := by
    rw [hChi]
    split <;> omega
  have hCO (j : Fin 3) : C.lower j ≤ C.upper j := ((hCLow j).1.trans (hF j).2.1).trans (hCHigh j).1
  have hCE : C.IsNestedIn E := fun j => ⟨by have h := (hLower j).1; omega, hCO j,
    by have h := (hUpper j).1; omega⟩
  refine ⟨E, hCE, ?_, ?_, ?_, hBoundaries⟩
  · intro j
    have hLo := (hBoundaries j).1
    have hHi := (hBoundaries j).2
    have hN := hCE j
    exact ⟨by omega, by omega, by omega⟩
  · intro j
    rw [hWidth]
    exact (roundUpMultiple_spec M.pos (width j)).1
  · intro j
    have hb := hBound j
    have hLo := (hCLow j).2
    have hHi := (hCHigh j).2
    have he := hWidth j
    have hR := (roundUpMultiple_spec M.pos (width j)).2.2
    change roundUpMultiple (M : ℕ) (width j) < width j + (M : ℤ) at hR
    dsimp only [width] at he hR
    push_cast
    omega

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_periodic_lookaheadBox_p2mProof_835959e7830d := @ContinuousRectangleTilings.exists_periodic_lookaheadBox_p2mProof_835959e7830d
